"""Ground a repository rule by joining its conclusion with a goal and its premises with known facts."""
from collections import defaultdict
from dataclasses import dataclass
from functools import lru_cache

import contract_argument_holes as partial
import open_obligation as local

j=partial.j


def atoms(nodes):
    return tuple(a for n in nodes for a in j.ct.induction.conjuncts(n))


@dataclass(frozen=True)
class Rule:
    decl: object
    variables: tuple
    post: object
    pre: tuple


@lru_cache(maxsize=4096)
def rules(d):
    if d.result or len(d.params)>9:
        return ()
    pres=atoms(j.clauses(d,"requires"))
    result=[]
    for post in j.clauses(d,"ensures"):
        if len(post.text)>4000:
            continue
        for bind,guards,atom in j.split(post):
            if not bind.keys() & d.params.keys():
                result.append(Rule(d,tuple((*d.params,*bind)),atom,(*pres,*atoms(guards))))
    return result


def unify(pattern,actual,variables,mapping):
    state={}
    if not j.ct.w.unify(j.form(pattern,variables),j.form(actual),state):
        return None
    text={j.form(n):j.fs.text(n) for n in j.subterms(actual)}
    out=dict(mapping)
    for k,v in state.items():
        if v not in text or (k in out and j.normalized(out[k])!=v):
            return None
        out[k]=text[v]
    return out


@dataclass(frozen=True)
class Fact:
    text: str
    calls: tuple=()


def positive_facts(cat,target,terms):
    """Unfold a visible Boolean head and project only its positive conjunctions."""
    focus=j.fs.Focus(cat,target)
    out={}
    def visit(raw,depth):
        n=j.parse_formula(raw)
        if n is None or raw in out or len(out)>=96:
            return
        out[raw]=Fact(raw)
        if depth>=2:
            return
        reduced=focus.reduce(raw,3)
        if reduced is not None:
            for a in atoms([reduced]):
                value=j.fs.text(a)
                if value!=raw and len(value)<=1800:
                    visit(value,depth+1)
    for term in terms:
        visit(term,0)
    return list(out.values())


def goal_scopes(cat,target):
    result={}
    for scope,_,_ in partial.scopes(target):
        result[scope]=None
    focus=j.fs.Focus(cat,target)
    focus.used.update(target.params)
    def visit(node,bind,guards):
        kind=node["kind"]
        if kind=="and":
            for child in node["children"]:
                visit(child,bind,guards)
        elif kind=="forall":
            visit(node["child"],(*bind,*node["bind"].items()),guards)
        elif kind=="implies":
            visit(node["child"],bind,(*guards,node["guard"]))
        else:
            result[partial.Scope(node["expr"],guards,bind)]=None
    for post in j.clauses(target,"ensures"):
        visit(focus.shape(j.fs.text(post)),(),())
    return list(result)[:16]


def table(facts):
    by_head=defaultdict(list)
    for f in facts:
        n=j.parse_formula(f.text)
        if n is not None:
            by_head[j.form(n)[0]].append((f,n))
    return by_head


def joins(rule,seed,bank):
    """Natural joins on shared parameters; retain alternative bindings when the same premise matches twice."""
    states=[(seed,())]
    for pre in rule.pre:
        new=list(states)
        seen={tuple(sorted(m.items())) for m,_ in states}
        for m,used in states:
            for fact,n in bank.get(j.form(pre)[0],()):
                mm=unify(pre,n,rule.variables,m)
                if mm is not None:
                    # A match with an already-complete binding still supplies evidence.
                    found=(*used,fact)
                    key=tuple(sorted(mm.items()))
                    if key in seen:
                        for i,(prior,evidence) in enumerate(new):
                            if prior==mm and len(evidence)<len(found):
                                new[i]=(mm,found)
                                break
                    else:
                        seen.add(key)
                        new.append((mm,found))
        states=sorted(new,key=lambda s:(-len(s[1]),-len(s[0])))[:64]
    return states


def call(cat,target,rule,m):
    d=rule.decl
    name=d.name if "self" in d.params else cat.call_owner(d,target)
    return j.ct.induction.branch.call_text(name,d.params,m)


def forward(cat,target,ruleset,facts):
    bank=table(facts)
    known={j.normalized(f.text) for f in facts}
    derived=[]
    for rule in ruleset:
        if rule.decl.library or not rule.pre:
            continue
        for m,evidence in joins(rule,{},bank):
            if len(evidence)!=len(rule.pre) or set(m)!=set(rule.variables):
                continue
            try:
                fact=j.fs.replace(rule.post,m)
            except ValueError:
                continue
            key=j.normalized(fact)
            if key not in known and len(fact)<=900:
                known.add(key)
                derived.append(Fact(fact,(call(cat,target,rule,m),)))
                if len(derived)>=40:
                    return derived
    return derived


@dataclass(frozen=True)
class Plan:
    scope: partial.Scope
    evidence: tuple
    calls: tuple
    needs: tuple

    def body(self,proof):
        steps=[*self.calls[:-1],*("assert("+x+");" for x in self.evidence)]
        if proof:
            steps.append(proof)
        steps.extend([*("assert("+x+");" for x in self.needs),self.calls[-1]])
        return self.scope.wrap("\n".join(steps))


def circular(goal,needs):
    key=j.normalized(goal)
    return any(j.form(a)==key for value in needs if (n:=j.parse_formula(value)) is not None for a in atoms([n]))


def build(catalog,target):
    cat=j.visible_transport.Catalog(catalog)
    pool=[r for d in cat.rules if d is not target and cat.call_owner(d,target) for r in rules(d)]
    by_goal=defaultdict(list)
    for rule in pool:
        by_goal[j.form(rule.post)[0]].append(rule)
    base=[j.fs.text(n) for n in atoms(j.clauses(target,"requires"))]
    schema=[r for r in pool if not r.decl.library]
    plans={}
    pruned=0
    for scope in goal_scopes(cat,target):
        goal=j.parse_formula(scope.goal)
        if goal is None:
            continue
        matches=[]
        for rule in by_goal.get(j.form(goal)[0],()):
            seed=unify(rule.post,goal,rule.variables,{})
            if seed is not None and rule.pre:
                matches.append((rule,seed))
        if not matches:
            continue
        facts=positive_facts(cat,target,[*base,*scope.guards])
        facts+=forward(cat,target,schema,facts)
        bank=table(f for f in facts if j.normalized(f.text)!=j.form(goal))
        for rule,seed in matches:
            for m,used in joins(rule,seed,bank):
                if not used or set(m)!=set(rule.variables):
                    continue
                try:
                    pre=[j.fs.replace(n,m) for n in rule.pre]
                except ValueError:
                    continue
                witness={j.normalized(f.text) for f in used}
                needs=tuple(dict.fromkeys(x for x in pre if j.normalized(x) not in witness))
                if circular(scope.goal,needs):
                    pruned+=1
                    continue
                if any(len(x)>1450 for x in needs):
                    continue
                support=tuple(dict.fromkeys(c for f in used for c in f.calls))
                plan=Plan(scope,tuple(dict.fromkeys(f.text for f in used)),(*support,call(cat,target,rule,m)),needs)
                overlap=len(local.words(scope.goal)&local.words(" ".join(plan.evidence)))
                plans[plan]=(len(needs),-len(used),-overlap,len(support),sum(map(len,needs)))
    return sorted(plans,key=plans.get)[:20],pruned


def probe(raw,target,plan):
    # Establish the matched facts before introducing any residual hypothesis.
    # Only the scratch goal is relaxed; accepted bodies are checked in the original file.
    conclusion=plan.scope.goal
    premises=partial.previous.conjunction(plan.needs)
    steps=[*plan.calls[:-1],*("assert("+x+");" for x in plan.evidence),
           "if "+premises+" {",plan.calls[-1],"assert("+conclusion+");","}"]
    cond="("+premises+") ==> ("+conclusion+")"
    scope=partial.Scope(cond,plan.scope.guards,plan.scope.bind)
    body=scope.wrap("\n".join(steps))
    patched=local.patch(raw,target,body,"").encode()
    post=next(n for n in j.p.rep.walk(target.node) if n.type=="ensures_clause")
    return (patched[:post.start_byte]+b"ensures true,\n"+patched[post.end_byte:]).decode()


def question(target,plan,entries):
    needs=partial.previous.conjunction(plan.needs)
    words=local.words(needs)
    env={**target.params,**dict(plan.scope.bind)}
    lines=["Prove this remaining Verus premise. Give local ghost statements in a rust fence. "
           "You may add a Boolean in a cut fence and its local proof in a derive fence.",
           "Variables "+", ".join(k+": "+v for k,v in env.items() if k in words or any(k in local.words(x) for x in plan.evidence)),
           "Prove "+needs, *("Established "+f for f in plan.evidence)]
    candidates=[*plan.scope.guards,*(j.fs.text(n) for n in j.clauses(target,"requires"))]
    for x in sorted(dict.fromkeys(candidates),key=lambda v:-len(words & local.words(v))):
        if x not in plan.evidence and len(words&local.words(x))>=2 and sum(map(len,lines))+len(x)<2000:
            lines.append("Given "+x)
    for entry in sorted(entries,key=lambda e:(e.name not in words,e.rank)):
        if entry.name in words and sum(map(len,lines))+len(entry.text)<3200:
            lines.append(entry.text)
    return "\n".join(lines) if sum(map(len,lines))<=3350 else None


def bodies(plan,reply):
    sec=local.sections(reply)
    proof=local.clean_stmts(sec.get("rust",sec.get("verus","")))
    cut=local.expression(sec.get("cut",""))
    derive=local.clean_stmts(sec.get("derive",""))
    blocks=[proof] if proof else []
    if cut and derive is not None:
        blocks.append("assert("+cut+") by {\n"+derive+"\n}\n"+(proof or ""))
    premise=partial.previous.conjunction(plan.needs)
    return list(dict.fromkeys(plan.body(stmt) for b in blocks for stmt in
                (b,"assert("+premise+") by {\n"+b+"\n}")))
