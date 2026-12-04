"""Infer relation families and argument positions from visible Horn contracts by unification."""
from collections import defaultdict
from dataclasses import dataclass
from itertools import product
from functools import lru_cache
import re

import state_contract_bridge as old

j, app, fs, p, sr = old.join, old.app, old.fs, old.p, old.sr


def fit(pattern, actual):
    bindings = {}
    return bindings if j.ct.w.unify(pattern,actual,bindings) else None


def walk(term):
    yield term
    for child in term[1:]:
        yield from walk(child)


@dataclass(frozen=True)
class Instance:
    call: str
    conclusion: str
    needs: tuple


class Relations:
    def __init__(self,cat,target,structural=False):
        self.rows = defaultdict(list)
        self.size = token_count if structural else len
        self.fact_limit = 160 if structural else 500
        for rule in app.laws(cat,target,(),size=self.size,post_limit=500 if structural else 1800):
            form = j.form(rule.fact,rule.types)
            if len(form)<2 or form[0].startswith("$"):
                continue
            self.rows[form[0]].append((form,rule))

    def instances(self,query,context,scope):
        root = fs.node(query)
        if root is None:
            return []
        wanted = j.form(root)
        pool = {}
        givens = []
        for raw in [query,*context]:
            node = fs.node(raw)
            if node is None:
                continue
            if raw!=query:
                givens.append(j.form(node))
            for child in j.subterms(node):
                pool.setdefault(j.form(child),fs.text(child))
        for name in scope:
            pool.setdefault((name,),name)
        out = []
        for pattern,rule in self.rows[wanted[0]]:
            initial = fit(pattern,wanted)
            if initial is None:
                continue
            conditions = (*rule.pre,*rule.guards)
            need = set(rule.decl.params) | (rule.types.keys() & sr.words(" ".join(map(fs.text,[rule.fact,*conditions]))))
            bindings = [initial]
            # Natural joins share a substitution across distinct antecedents and the goal.
            for pre in conditions:
                source = j.form(pre,rule.types)
                matches = [m for fact in givens if (m:=fit(source,fact)) is not None]
                extensions = []
                for env in bindings:
                    for m in matches:
                        if all(k not in env or env[k]==v for k,v in m.items()):
                            joined = {**env,**m}
                            if joined not in extensions:
                                extensions.append(joined)
                bindings = (extensions+[b for b in bindings if b not in extensions])[:8]
            for env in bindings:
                if any(term not in pool for term in env.values()):
                    continue
                fixed = {k:pool[v] for k,v in env.items()}
                missing = [k for k in rule.types if k in need and k not in fixed]
                if len(missing)>2:
                    continue
                domains = [[x for x in scope if app.type_ok(rule.types[k],x,scope,rule.decl)][:4] for k in missing]
                for choice in product(*domains):
                    args = {**fixed,**dict(zip(missing,choice))}
                    if any(not app.type_ok(rule.types[k],v,scope,rule.decl) for k,v in args.items()):
                        continue
                    d = rule.decl
                    call = j.ct.induction.branch.call_text(d.name if "self" in d.params else rule.path,d.params,args)
                    try:
                        needs = tuple(app.subst(v,args) for v in conditions)
                        fact = app.subst(rule.fact,args)
                    except ValueError:
                        continue
                    value = Instance(call,fact,needs)
                    if value not in out and max(map(self.size,(fact,*needs)))<=self.fact_limit:
                        out.append(value)
        known = set(givens)
        out.sort(key=lambda row:sum(j.normalized(v) not in known for v in row.needs))
        return out[:12]


def positions(raw,goal,context,scope):
    """Mark arguments on distinct AST branches, by origin in the goal and caller facts."""
    node = fs.node(raw)
    if node is None:
        return None
    shape = j.form(node)
    if len(shape)<3:
        return None
    observable = {j.form(x):fs.text(x) for x in j.subterms(node) if sr.words(fs.text(x)) & scope.keys()}
    goal_terms = set(walk(j.normalized(goal)))
    fact_terms = {v for raw_fact in context for v in walk(j.normalized(raw_fact))}
    for i, first in enumerate(shape[1:]):
        for n, second in enumerate(shape[1:]):
            if i==n:
                continue
            left = [t for t in walk(first) if t in observable and t in fact_terms]
            right = [t for t in walk(second) if t in observable and t in goal_terms]
            for a,b in product(left,right):
                if a!=b:
                    def abstract(t):
                        if t==a:
                            return ("$from",)
                        if t==b:
                            return ("$to",)
                        return (t[0],*(abstract(x) for x in t[1:])) if len(t)>1 else ("$other",)
                    return abstract(shape),observable[a],observable[b]
    return None


def atomic_facts(facts):
    result = []
    for fact in facts:
        node = fs.node(fact)
        if node is None:
            result.append(fact)
        else:
            result.extend(fs.text(v) for v in j.ct.induction.conjuncts(p.unwrap(node)))
    return j.unique(result)


@lru_cache(maxsize=8192)
def token_count(raw):
    if isinstance(raw,bytes):
        raw=raw.decode()
    return len(re.findall(r"\w+|[^\w\s]",raw))


def compact_card(groups):
    lines = ['Choose up to two provable relations useful for the goal. Return {"families":[integer IDs]}.']
    goals = j.unique(g["goal"] for g in groups)
    def display(raw,limit):
        if len(raw)<=limit:
            return raw
        # Excerpts contain only original tokens. In particular an abbreviation
        # can never shadow a state parameter or a quantified variable.
        half=(limit-5)//2
        tokens=list(re.finditer(r"\w+|[^\w\s]",raw))
        left=max((m.end() for m in tokens if m.end()<=half),default=0)
        right=min((m.start() for m in tokens if len(raw)-m.start()<=half),default=len(raw))
        return raw[:left]+" ... "+raw[right:]
    for i,g in enumerate(groups):
        lines.append(f'{i} [G{goals.index(g["goal"])}] '+display(g["example"],110))
    for i,goal in enumerate(goals):
        lines.append(f'G{i}: '+display(goal,93))
    for fact in j.unique(v for g in groups for v in g["context"]):
        desc="Given: "+fact
        if len("\n".join([*lines,desc]))<=1200:
            lines.append(desc)
    return "\n".join(lines)


def build(cat,target,*,split_context=True,structural=None):
    if target is None or target.mode!="proof" or target.result:
        return None
    cat = j.visible_transport.Catalog(cat)
    if structural is None:
        structural=split_context
    grammar = Relations(cat,target,structural)
    groups = {}
    direct = []
    limits = dict(size=token_count,post_limit=600,goal_limit=140,reserved=set()) if structural else {}
    for scope,bind,guards,goal,context in old.observations(cat,target,**limits):
        if split_context:
            context = atomic_facts(context)
        context = [v for v in context if grammar.size(v)<=grammar.fact_limit][:8]
        known = {j.normalized(f) for f in context}
        local = dict(scope=scope,bind=bind,guards=guards,goal=goal)
        for consumer in grammar.instances(goal,context,scope):
            needs = atomic_facts(consumer.needs) if split_context else consumer.needs
            gaps = [v for v in needs if j.normalized(v) not in known]
            if not gaps:
                body = old.proof(local,[consumer.call])
                if body not in direct:
                    direct.append(body)
            for gap in gaps:
                if j.normalized(gap)==j.normalized(goal):
                    continue
                assignment = positions(gap,goal,context,scope)
                if not assignment:
                    continue
                signature,source,dest = assignment
                producers = [a for a in grammar.instances(gap,context,scope) if a.call!=consumer.call]
                siblings = []
                for need in gaps:
                    if need==gap:
                        continue
                    helper = next((x for x in grammar.instances(need,context,scope) if x.call!=consumer.call and
                                  all(j.normalized(v) in known for v in x.needs)),None)
                    if helper:
                        siblings.append(helper.call)
                group = groups.setdefault((goal,signature),dict(goal=goal,example=gap,source=source,destination=dest,
                        context=context,plans=[],examples={},signature=str(signature),anchored=False))
                # A bridge may be discharged automatically. Include both certificate forms.
                for helper in [*producers[:3],None]:
                    lines = []
                    if helper:
                        for sub in helper.needs:
                            if j.normalized(sub) not in known and j.normalized(sub)!=j.normalized(gap):
                                child = next((v for v in grammar.instances(sub,context,scope)
                                              if v.call not in (helper.call,consumer.call) and
                                              all(j.normalized(w) in known for w in v.needs)),None)
                                if child:
                                    lines.append(child.call)
                        lines.append(helper.call)
                        group["anchored"] = True
                    lines.extend(["assert(("+gap+"));",*siblings,consumer.call])
                    body = old.proof(local,j.unique(lines))
                    if body not in group["plans"]:
                        group["plans"].append(body)
                        group["examples"][body]=(gap,source,dest)
    ranked = sorted(groups.values(),key=lambda g:(not g["anchored"],-min(len(g["plans"]),8)))[:4]
    if not ranked and not direct:
        return None
    prompt = ""
    if len(ranked)>1 and structural:
        prompt=compact_card(ranked)
    elif len(ranked)>1:
        lines = ['Choose up to two relation families that are most likely provable from the given facts and useful for their goals. Return JSON with key families and an array of integer IDs.']
        for i,g in enumerate(ranked):
            line = f'{i}  {g["example"]}'
            if len(line)>210:
                break
            if i==0 or g["goal"]!=ranked[i-1]["goal"]:
                line+='  for '+g["goal"]
            if len("\n".join([*lines,line]))>1050:
                break
            lines.append(line)
        ranked = ranked[:len(lines)-1]
        if len(ranked)>1:
            facts = j.unique(v for g in ranked for v in g["context"])
            for fact in facts:
                if len("\n".join([*lines,fact]))<1200:
                    lines.append("Given: "+fact)
            prompt="\n".join(lines)
    return dict(groups=ranked,direct=direct[:2],prompt=prompt)


def decode(state,raw):
    if not isinstance(raw,dict) or not isinstance(raw.get("families"),list):
        return []
    return j.unique(i for i in raw["families"] if type(i) is int and 0<=i<len(state["groups"]))[:2]


def plans(state,selected):
    bodies = [("complete",b) for b in state["direct"]]
    for i in selected:
        bodies.extend((i,b) for b in state["groups"][i]["plans"])
    seen = set()
    for family,body in bodies:
        if body not in seen:
            seen.add(body)
            yield family,body

