"""Join a producer guarantee to a consumer premise, abstracting over a quantified input when needed."""
from collections import defaultdict
from dataclasses import dataclass
from dataclasses import replace
from itertools import islice, product
import json
import re

import partial_premise_application as syntax
import premise_join as join

j,p,fs = syntax.j,syntax.p,syntax.fs


@dataclass(frozen=True)
class Edge:
    consumer: str
    premise: str
    producer: str
    relation: str
    body: str
    without_producer: str
    without_consumer: str
    score: tuple
    abstracted: bool
    goal: str
    remaining: tuple
    without_transport: str = ""
    # Present for the residual-search client; positional arguments follow declaration order.
    source_args: tuple = ()
    consumer_args: tuple = ()
    binder: str = ""
    binder_type: str = ""
    predicate: str = ""
    alias: str = ""


def same_type(left,right):
    return left.removeprefix("crate::")==right.removeprefix("crate::")


def completions(decl,seed,bank,skip=()):
    missing = [k for k in decl.params if k not in seed and k not in skip]
    if len(missing)>2:
        return
    domains = [[v for v,s in bank.items() if same_type(s,decl.params[k])][:4] for k in missing]
    for values in islice(product(*domains),12):
        yield {**seed,**dict(zip(missing,values))}


def invocation(search,decl,env):
    path = decl.name if "self" in decl.params else search.cat.call_owner(decl,search.target)
    return j.ct.induction.branch.call_text(path,decl.params,env)


def facts_of(search,kind):
    sl = syntax.obs.old.sl
    found = {}
    def project(node, owner, env, depth):
        if len(found)>=80:
            return
        for atom in sl.project.guard.conjuncts(node):
            if atom.type in j.sr.COMMENTS:
                continue
            try:
                value = fs.replace(atom,env)
            except ValueError:
                continue
            if not value or len(value)>2200 or value in found:
                continue
            parsed = j.parse_formula(value)
            if parsed is None or parsed.has_error:
                continue
            found[value] = parsed
            if depth>=3:
                continue
            hit = sl.decl_for(search.cat,owner,atom)
            if not hit:
                app = sl.project.guard.spec_application(atom)
                if app and app[2] and app[1]:
                    receiver = fs.text(app[1][0])
                    sort = owner.params.get(receiver,"").removeprefix("crate::")
                    if receiver=="self":
                        sort = "::".join((*owner.module,owner.owner))
                    choices = [d for d in search.cat.byname.get(app[0],()) if d.mode=="spec" and not d.library
                               and d.key==sort+"::"+app[0] and len(d.params)==len(app[1])
                               and search.cat.call_owner(d,search.target)]
                    if len(choices)==1:
                        cand, = choices
                        body_node = p.arg(cand.node,"body")
                        if body_node is not None and (cand.module==owner.module or
                              cand.public and re.search(rb"\bopen\b",cand.node.text[:body_node.start_byte-cand.node.start_byte])):
                            hit = cand,app[1]
            if not hit:
                continue
            callee,args = hit
            body = sl.project.spec.simple(callee)
            if body is not None:
                project(body,callee,dict(zip(callee.params,(fs.replace(a,env) for a in args))),depth+1)
    for n in j.clauses(search.target,kind):
        project(n,search.target,{},0)
    return list(found.values())


def weak_seeds(post, goals, variables):
    # Preserve a common predicate application and everything except one argument.
    for goal in goals:
        full = join.unify(post,goal,variables,{})
        if full is not None:
            yield full,2
            continue
        a = syntax.obs.old.sl.project.guard.spec_application(post)
        b = syntax.obs.old.sl.project.guard.spec_application(goal)
        if not a or not b or a[0]!=b[0] or a[2]!=b[2] or len(a[1])!=len(b[1]):
            continue
        env = {}
        different = 0
        for x,y in zip(a[1],b[1]):
            match = join.unify(x,y,variables,env)
            if match is None:
                different += 1
            else:
                env = match
        if different==1 and env:
            yield env,1


def opened(decl, facts, bank, binder):
    for seed,known in syntax.derive(None,decl,{},facts)[:4]:
        # Keep only caller-supported producer applications, or premise-free producers.
        if not known and j.clauses(decl,"requires"):
            continue
        slots = [None,*(k for k,t in decl.params.items() if k not in seed and "spec_fn" not in t)]
        for slot in slots:
            for env in completions(decl,seed,bank,(slot,) if slot else ()):
                if slot:
                    env[slot] = binder
                yield env,decl.params[slot] if slot else "",len(known)


def replace_node(root, expr, replacement):
    a,b = expr.start_byte-root.start_byte,expr.end_byte-root.start_byte
    return (root.text[:a]+replacement.encode()+root.text[b:]).decode()


def quantified_patterns(need, decl, marker):
    n = p.unwrap(need)
    if n.type!="quantifier_expression" or not n.text.lstrip().startswith(b"forall"):
        return
    bind = j.sr.parameters(n.named_children[0])
    if len(bind)!=1:
        return
    var, = bind
    body = p.arg(n,"body")
    for x in p.rep.walk(body):
        if x.type!="call_expression":
            continue
        head,args = p.call(x)
        if "spec_fn" not in decl.params.get(head,"") or len(args)!=1 or fs.text(args[0])!=var:
            continue
        pattern = j.parse_formula(replace_node(body,x,marker))
        if pattern is not None:
            yield head,pattern


def build(search,transport=None,*,linked=False):
    raw = search.target.node.text.decode()
    marker,binder,alias = "premise_hole","premise_input","premise_relation"
    while any(re.search(r"\b"+k+r"\b",raw) for k in (marker,binder,alias)):
        marker,binder,alias = marker+"_",binder+"_",alias+"_"
    facts = facts_of(search,"requires")
    goals = facts_of(search,"ensures")
    bank = syntax.typed_terms(search,facts)
    rules = [d for d in search.cat.rules if not d.library and d is not search.target and not d.result
             and len(d.params)<=9 and search.cat.call_owner(d,search.target)]
    guarantees = defaultdict(dict)
    for n in (() if linked else facts):
        term = fs.text(n)
        guarantees[(j.form(n)[0],False)][("",term)] = (None,"assert({ "+term+" });",n,"",1,())
    for d in rules:
        for env,typ,known in opened(d,facts,bank,binder):
            call = invocation(search,d,env)
            for post in join.atoms(j.clauses(d,"ensures")):
                try:
                    term = fs.replace(post,env)
                except ValueError:
                    continue
                if len(term)>1250 or (typ and binder not in j.sr.words(term)):
                    continue
                node = j.parse_formula(term)
                if node is not None:
                    guarantees[(j.form(node)[0],bool(typ))][(call,term)] = (
                        d,call,node,typ,known,tuple(env[k] for k in d.params) if linked else ())
    edges = {}
    for d in rules:
        seeds = {}
        for post in join.atoms(j.clauses(d,"ensures")):
            for goal in goals:
                for env,rank in weak_seeds(post,[goal],d.params):
                    key = tuple(sorted(env.items()))
                    if key not in seeds or rank>seeds[key][0]:
                        seeds[key] = rank,fs.text(goal)
        if not seeds:
            continue
        for need in join.atoms(j.clauses(d,"requires")):
            patterns = [("",need),*quantified_patterns(need,d,marker)]
            for lifted,pattern in patterns:
                items = guarantees.get((j.form(pattern)[0],bool(lifted)),{})
                for source,step,conclusion,typ,known,source_args in items.values():
                    if source is d:
                        continue
                    match = join.unify(pattern,conclusion,(*d.params,marker),{})
                    if match is None:
                        continue
                    relation = match.pop(marker,"")
                    if lifted and (binder not in j.sr.words(relation) or any(binder in j.sr.words(v) for v in match.values())):
                        continue
                    for pairs,(rank,caller_goal) in seeds.items():
                        seed = dict(pairs)
                        if any(k in seed and j.normalized(seed[k])!=j.normalized(v) for k,v in match.items()):
                            continue
                        seed.update(match)
                        # An already goal-bound function is a valid alternative to the abstracted producer.
                        actuals = [seed.get(lifted)] if lifted and lifted in seed else []
                        if lifted:
                            actuals.append("|"+binder+": "+typ+"| "+relation)
                        for actual in actuals or [None]:
                            joined = dict(seed)
                            if lifted:
                                joined[lifted] = alias
                            for fixed,used in syntax.derive(None,d,joined,facts)[:2]:
                                for env in completions(d,fixed,bank):
                                    consumer = invocation(search,d,env)
                                    if lifted:
                                        original = p.unwrap(need)
                                        formal, = j.sr.parameters(original.named_children[0])
                                        body = fs.replace(p.arg(original,"body"),{**env,formal:binder})
                                        prefix = "let "+alias+" = "+actual+";\n"
                                        intro = "assert forall |"+binder+": "+typ+"| "+body+" by {\n"
                                        statements = prefix+intro+step+"\n}\n"
                                        erased = prefix+intro+"}\n"
                                    else:
                                        statements = step+"\n"
                                        erased = ""
                                    formula = relation if lifted else fs.text(conclusion)
                                    remaining = tuple(fs.replace(n,env) for n in j.clauses(d,"requires")
                                                      if fs.text(n)!=fs.text(need) and len(n.text)<900)
                                    priority = (rank,bool(lifted),bool(source),known+len(used),-len(statements),-len(consumer))
                                    edge = Edge(d.key,fs.text(need),source.key if source else "caller premise",
                                                formula,statements+consumer,erased+consumer,statements,priority,
                                                bool(lifted),caller_goal,remaining)
                                    if linked:
                                        edge=replace(edge,source_args=source_args,consumer_args=tuple(env[k] for k in d.params),
                                            binder=binder,binder_type=typ,predicate=actual or "",alias=alias)
                                    if edge.body not in edges or priority>edges[edge.body].score:
                                        edges[edge.body] = edge
                                    if lifted and transport:
                                        for suffix in transport(search,caller_goal,d,lifted,typ,alias):
                                            def append(code):
                                                return code+"\n"+suffix
                                            linked = replace(edge,body=append(edge.body),without_transport=edge.body,
                                                without_producer=append(edge.without_producer),
                                                without_consumer=append(edge.without_consumer),score=(*priority,1))
                                            edges[linked.body] = linked
    return sorted(edges.values(),key=lambda e:e.score,reverse=True)[:96]


def local_choice(edges):
    # One fixed acceptance obligation per model request; no cross-function context.
    sites = defaultdict(list)
    for i,e in enumerate(edges):
        if len(e.relation)<=300 and len(e.premise)<=440:
            sites[(e.consumer,e.premise,e.goal)].append(i)
    for (_,premise,goal),indices in sites.items():
        groups = defaultdict(list)
        for i in indices:
            groups[edges[i].relation].append(i)
        if len(groups)<2:
            continue
        options = list(groups.items())[:6]
        prompt = ("Select the intermediate fact(s) that support the desired conclusion and leave provable premises. "
                  "Return JSON {\"allow\":[1]} with one or two relation IDs. Each ID retains all its grounded proofs.\n"
                  +"Desired conclusion "+goal[:300]+"\nPremise pattern "+premise+"\n"
                  +"\n".join(str(k)+". "+rel+"  via "+edges[ids[0]].producer.rsplit("::",1)[-1]
                             +" ; then need "+next(iter(edges[ids[0]].remaining),"(none)")[:150]
                             for k,(rel,ids) in enumerate(options,1)))
        return prompt,[ids for _,ids in options]
    return "",[]


def constrained(text,groups):
    try:
        ids = json.loads(re.sub(r"^```(?:json)?\s*|\s*```$","",text.strip()))["allow"]
    except (ValueError,KeyError,TypeError):
        return []
    if not isinstance(ids,list) or not 1<=len(ids)<=2 or not all(type(i) is int and 1<=i<=len(groups) for i in ids):
        return []
    return list(dict.fromkeys(k for i in ids for k in groups[i-1]))
