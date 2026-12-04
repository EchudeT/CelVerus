"""Infer scoped proof obligations from a masked target and compile a shared relation at its uses."""
from collections import defaultdict
from itertools import islice, product
import json
import re

import loop_obligations as loops
import partial_premise_application as match
import premise_join as joins
from contract_evidence import a, facts, flat, words

j = joins.j
BAD = re.compile(r"\b(?:proof_from_false|uninterp|axiom|unsafe|fn|requires|ensures|decreases_when|external|assume|admit|unreachable|panic)\b|#\s*!?\[\s*(?:verifier|cfg)|\binclude\w*!")
FIELD = re.compile(r"\?([A-Za-z_]\w*)")


def inherited(view):
    """Resolve the trait implemented by the surrounding impl, including renamed parameters."""
    target = view.target
    node = target.node.parent
    while node and node.type != "impl_item":
        node = node.parent
    trait = a.arg(node,"trait") if node else None
    if trait is None:
        return None
    name = flat(trait).partition("<")[0].split("::")[-1]
    options = [d for d in view.cat.byname[target.name] if d.kind == "trait_item" and
               d.owner == name and len(d.params) == len(target.params)]
    return options[0] if len(options) == 1 else None


def interface(view, role):
    clauses = facts(view.target, role)
    decl = inherited(view)
    if decl:
        env = dict(zip(decl.params, view.target.params))
        clauses.extend(j.fs.replace(n, env) for n in j.clauses(decl, role))
    return list(dict.fromkeys(clauses))


def select_contracts(view, entry, goals, program):
    """Backward conclusion matches and forward premise matches share the same substitution."""
    entry_nodes = [n for v in entry if (n := j.parse_formula(v)) is not None]
    goal_nodes = [n for v in goals if (n := j.parse_formula(v)) is not None]
    query = words(" ".join([*goals, program]))
    signature = lambda n: j.form(n)[0]
    by_head = defaultdict(list)
    for node in entry_nodes:
        by_head[signature(node)].append(node)
    choices = []
    for d in view.cat.decls:
        if d.library or d is view.target:
            continue
        path = view.cat.call_owner(d, view.target)
        if not path:
            continue
        body = a.arg(d.node, "body")
        if d.mode == "spec":
            if d.name in query and body is not None and len(body.text) < 1350:
                head = d.node.text[:body.start_byte-d.node.start_byte]
                if d.module == view.target.module or b"open" in head.split():
                    choices.append(((2,0,0), path + str(d.params) + " = " + flat(body)))
            continue
        if d.mode != "proof" and d.name not in query:
            continue
        req, post = j.clauses(d,"requires"), j.clauses(d,"ensures")
        atoms = joins.atoms(post)
        seeds = [{}]
        for effect in atoms:
            for goal in goal_nodes:
                env = {}
                if signature(effect) == signature(goal) and match.aligned(effect,goal,d.params,env):
                    if all(view.target.params.get(actual, d.params[k]) == d.params[k] for k,actual in env.items()):
                        seeds.append(env)
        signals = words(" ".join(flat(n) for n in post))
        overlap = len(query & signals)
        if len(seeds) == 1 and not overlap and d.name not in query:
            continue
        states = []
        for seed in seeds:
            env = dict(seed)
            grounded = 0
            for n in req:
                for known in by_head.get(signature(n), ()):
                    attempt = dict(env)
                    if match.aligned(n,known,d.params,attempt):
                        env = attempt
                        grounded += 1
                        break
            states.append((grounded, len(env), env))
        grounded, _, env = max(states,key=lambda item:item[:2])
        bindings = ", ".join(f"{k}={v}" for k,v in env.items() if k != v)
        header = f"{path}(" + ", ".join(f"{k}: {v}" for k,v in d.params.items()) + ")"
        if d.result:
            header += " -> " + a.txt(a.arg(d.node,"return_type"))
        def display(n):
            value = flat(n)
            return "E"+str(entry.index(value)) if value in entry else value
        line = header + " requires " + ", ".join(map(display,req)) + " ensures " + ", ".join(map(flat,post))
        if bindings:
            line += " [binding " + bindings + "]"
        score = (3*int(len(seeds)>1)+2*int(d.name in query)+int(grounded>0), overlap/max(1,len(signals))**.5,grounded)
        choices.append((score,line))
    kept = []
    for _,line in sorted(choices,key=lambda pair:(pair[0],-len(pair[1]),pair[1]),reverse=True):
        if len(kept)<10 and sum(map(len,kept))+len(line)<=3700:
            kept.append(line)
    return kept


def edits_for(view):
    if view.target.mode == "proof":
        return {}, {}
    headers = {"L"+str(i):loops.analyze(view,[],selected=n) for i,n in enumerate(loops.loops(view.target))}
    sites = [s for s in a.sites(view) if s.kind == "before" or s.kind == "value" and s.rank >= 90]
    return {k:h for k,h in headers.items() if h}, {"S"+str(i):s for i,s in enumerate(sites)}


def packet(view):
    t = view.target
    entry, goals = interface(view,"requires"), interface(view,"ensures")
    headers, sites = edits_for(view)
    body = a.arg(t.node,"body")
    text = flat(body) if t.mode != "proof" else ""
    card = dict(parameters=t.params, result=a.txt(a.arg(t.node,"return_type")), function=t.name,
                entry={"E"+str(i):v for i,v in enumerate(entry)}, ensures=goals)
    card["contracts"] = select_contracts(view,entry,goals,text)
    plans = []
    if t.mode == "proof":
        plans, _ = joins.build(view.cat,t)
        plans = [p for p in plans if sum(map(len,p.needs))+len(p.scope.goal)<900][:4]
        card["routes"] = [dict(scope=dict(p.scope.bind),when=p.scope.guards,goal=p.scope.goal,
                               missing=p.needs,compiled_calls=p.calls) for p in plans]
        guide = ('Propose a useful intermediate Boolean relation. The program checks entry => relation and '
                 'relation => goal. Return JSON {"plans":[{"relation":"Verus Boolean","derive":"statements '
                 'to establish relation","use":"statements using it for all ensures","measure":"optional '
                 'decreases expression"}]}. An optional integer route selects a listed route and inserts '
                 'the relation proof before its generated calls inside its scope. Without route use function '
                 'scope. For a return value end use with the result expression. Variables needed by use may '
                 'be declared in derive. Supply up to two alternatives. ')
    else:
        card["control_flow"] = text
        card["loops"] = {k:dict(guard=h.guard,updates=h.updates, automatic_bound=h.bound,
                                automatic_decreases=h.measure) for k,h in headers.items()}
        card["sites"] = {k:[s.kind,s.syntax[:140],s.previous[:65]] for k,s in sites.items()}
        guide = ('Supply shared Verus relations for the displayed control flow. For every loop the same '
                 'invariant must be established before entry, preserved by its updates, and suffice at exit. '
                 'For straight-line paths connect ghost values, calls and ensures. Return JSON {"plans":['
                 '{"loops":{"L0":["invariant expression"]},"edits":{"S0":"payload"},'
                 '"relations":{"R":"Boolean expression"}}]}. Use $R at multiple edits to insert one relation. '
                 'At a value site supply its ghost initializer, at a before site supply proof statements. '
                 'The compiler adds loop bounds and decreases automatically. Omit unused sites. Up to two plans. ')
    prompt = guide + ('Use ?variable to enumerate in-scope variables of its type. Use only available facts and '
                      'contracts. No assumptions. Return JSON only.\n') + json.dumps(card,ensure_ascii=False)
    return prompt, (plans,headers,sites)


def automatic(view, state):
    plans,headers,_ = state
    if headers:
        yield executable(view,headers,{},{"loops":{k:[] for k in headers}})
    for plan in plans:
        if not plan.needs and view.target.mode == "proof" and not view.target.result:
            yield a.logic.patch(view.raw,view.target,plan.body(""),"")


def variants(obj, diagnostic):
    """Switch one failed obligation while keeping bindings shared by the other uses."""
    first, second = obj["plans"][:2]
    if not isinstance(first,dict) or not isinstance(second,dict):
        return
    if "relation" in first:
        if first.get("relation") != second.get("relation") or first.get("route") != second.get("route"):
            return
        fields = ("measure",) if "decreases" in diagnostic else ("derive","use")
    else:
        fields = ("loops","edits") if "invariant" in diagnostic or "decreases" in diagnostic else ("edits","loops")
        if first.get("relations") != second.get("relations"):
            return
    for key in fields:
        if key in second and first.get(key) != second[key]:
            yield {**first,key:second[key]}


def clean(value, expr=False):
    if not isinstance(value,str) or len(value)>5200 or BAD.search(value) or a.logic.TRUST.search(value):
        return False
    return bool(a.logic.expression(value)) if expr else a.logic.clean_stmts(value) is not None


def executable(view, headers, sites, plan):
    replacements = []
    rel = plan.get("relations",{})
    def expand(s):
        return re.sub(r"\$(\w+)", lambda m:"("+rel[m[1]]+")",s)
    for key, lines in plan.get("loops",{}).items():
        h = headers[key]
        if not isinstance(lines,list) or not all(clean(expand(s),True) for s in lines):
            return
        rules = list(dict.fromkeys([*(s for s in (h.bound,) if s),*map(expand,lines)]))
        clauses=loops.loop_clauses(h.loop,"invariant")
        decreases=loops.loop_clauses(h.loop,"decreases")
        body=a.arg(h.loop,"body")
        at=(clauses[0].children[0].end_byte if clauses else decreases[0].start_byte if decreases else body.start_byte)
        if rules:
            replacements.append((at,at,("\n" if clauses else "\ninvariant\n")+",\n".join(rules)+",\n"))
        if h.measure and not decreases:
            replacements.append((body.start_byte,body.start_byte,"\ndecreases "+h.measure+",\n"))
    for key, payload in plan.get("edits",{}).items():
        site = sites[key]
        value = expand(payload)
        if not clean(value,site.kind=="value"):
            return
        replacements.append((site.start,site.end,value if site.kind=="value" else "\nproof {\n"+value+"\n}\n"))
    raw = view.raw
    for lo,hi,v in reversed(sorted(replacements,key=lambda r:r[:2])):
        raw = raw[:lo]+v.encode()+raw[hi:]
    return raw.decode() if replacements else None


def candidates(view, state, reply):
    routes,headers,sites = state
    try:
        obj = json.loads(re.sub(r"^\x60{3}(?:json)?\s*|\s*\x60{3}$","",reply.strip()))
    except ValueError:
        return
    if not isinstance(obj,dict) or not isinstance(obj.get("plans"),list):
        return
    seen = set()
    for plan in obj["plans"][:2]:
        if not isinstance(plan,dict):
            continue
        raw=json.dumps(plan)
        keys=list(dict.fromkeys(FIELD.findall(raw)))
        domains=[[k,*[v for v,t in view.target.params.items() if v!=k and t==view.target.params[k]]]
                 for k in keys if k in view.target.params]
        if len(domains)!=len(keys):
            continue
        for args in islice(product(*domains),4):
            bound=dict(zip(keys,args))
            proposal=json.loads(FIELD.sub(lambda m:bound[m[1]],raw))
            try:
                if view.target.mode=="proof":
                    expr=proposal["relation"]
                    derive,use=(proposal.get(k,"") for k in ("derive","use"))
                    measure=proposal.get("measure","")
                    if not clean(expr,True) or not clean(derive) or not clean(use) or measure and not clean(measure,True):
                        continue
                    proof=derive+"\nassert("+expr+");\n"+use
                    if "route" in proposal:
                        idx=proposal["route"]
                        if type(idx)!=int or not 0<=idx<len(routes):
                            continue
                        proof=routes[idx].body(proof)
                    src=a.logic.patch(view.raw,view.target,proof,measure)
                else:
                    src=executable(view,headers,sites,proposal)
            except (TypeError,ValueError,KeyError,AttributeError):
                continue
            if src and src!=view.original and src not in seen:
                seen.add(src)
                yield src
