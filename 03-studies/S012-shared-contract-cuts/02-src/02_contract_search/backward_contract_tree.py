"""Backward chaining over visible Verus contracts with a single scoped residual per branch."""
from collections import defaultdict, deque
from dataclasses import dataclass
from functools import lru_cache
import re

import induction_residuals as induction
import premise_join as join
import residual_proof as proof
import transition_slicing as slicing

j, p = join.j, join.j.p
HOLE = "/* residual proof */"
DEPTH, WIDTH = 3, 30


@dataclass(frozen=True)
class Branch:
    goal: str
    prefix: str
    suffix: str
    facts: tuple
    bind: tuple
    rules: tuple
    measure: str = ""

    def body(self, step):
        return self.prefix + step + self.suffix

    def descend(self, goal, frame, rule, facts=(), bind=()):
        before, after = frame.split(HOLE)
        return Branch(goal, self.prefix+before, after+self.suffix, (*self.facts,*facts),
                      (*self.bind,*bind), (*self.rules,rule), self.measure)


@lru_cache(maxsize=8192)
def key(raw):
    return j.normalized(raw)


def printed(node, mapping):
    return j.fs.replace(node, mapping)


def type_head(typ):
    return typ.split("<",1)[0].split("::")[-1].strip("& ")


def visible_types(expression, env):
    return {type_head(v) for k,v in env.items() if k in proof.local.words(expression)}


def interval(node):
    for upper in ("<","<="):
        pair=p.binary(node,upper)
        if pair:
            for lower in ("<","<="):
                lhs=p.binary(pair[0],lower)
                if lhs:
                    return (j.fs.text(lhs[0]),lower,j.fs.text(lhs[1]),upper,j.fs.text(pair[1]))


def bounds(rule,m,missing,facts):
    for pre in rule.pre:
        required=interval(pre)
        if not required:
            continue
        lo,left,x,right,hi=required
        if {lo,hi}!=missing or x not in m or any(rule.decl.params.get(k) not in ("int","nat") for k in missing):
            continue
        for fact in facts:
            node=j.parse_formula(fact.text)
            actual=interval(node) if node is not None else None
            if actual and key(actual[2])==key(m[x]):
                a,l,_,r,b=actual
                dl=int(l=="<")-int(left=="<")
                dh=int(right=="<")-int(r=="<")
                def shifted(v,k):
                    return v if k==0 else "("+v+(" + 1)" if k>0 else " - 1)")
                yield {**m,lo:shifted(a,dl),hi:shifted(b,dh)}


class Tree:
    def __init__(self, search):
        self.search = search
        self.ev = proof.Evidence(search.cat, search.target)
        self.index = defaultdict(list)
        for decl in self.ev.cat.rules:
            if decl is search.target or not self.ev.cat.call_owner(decl,search.target):
                continue
            for rule in join.rules(decl):
                forms=[(rule.post,None)]
                if not decl.library and rule.post.type=="call_expression":
                    hit=slicing.decl_for(self.ev.cat,decl,rule.post)
                    if hit:
                        spec,args=hit
                        expr=slicing.project.spec.simple(spec)
                        if expr is not None and len(expr.text)<=520:
                            try:
                                inner=j.parse_formula(printed(expr,dict(zip(spec.params,map(j.fs.text,args)))))
                            except ValueError:
                                inner=None
                            if inner is not None and not inner.has_error:
                                forms.append((inner,None))
                    for fact in join.positive_facts(self.ev.cat,decl,(j.fs.text(rule.post),))[1:]:
                        node=j.parse_formula(fact.text)
                        if node is not None and len(fact.text)<=520 and not node.has_error:
                            forms.append((node,None))
                pair=p.binary(rule.post,"<==>") or p.binary(rule.post,"==")
                if pair:
                    forms.extend((a,b) for a,b in (pair,pair[::-1]) if len(j.form(a,rule.variables))>1)
                for pattern,rhs in forms:
                    shape=j.form(pattern,rule.variables)
                    if len(shape)>1 or shape[0].startswith("call:"):
                        self.index[shape[0]].append((rule,pattern,rhs))

    def roots(self):
        ev=self.ev
        for scope in join.goal_scopes(ev.cat,ev.target):
            if len(scope.goal)>850:
                continue
            before,after=scope.wrap(HOLE).split(HOLE)
            yield Branch(scope.goal,before,after,tuple(dict.fromkeys([*scope.guards,*ev.givens])),
                         scope.bind,())

    def recurrence(self):
        target=self.ev.target
        if not induction.rank.applicable(self.search.cat,target) or len(self.search.roots)!=1:
            return
        root=self.search.roots[0]
        if root.guards or root.bind:
            return
        for edge in induction.rank.edges(self.search.cat,target):
            if not edge.unfold:
                continue
            lets,call,_,posts=induction.rank.components(target,edge)
            plan=induction.rank.compile_plan(target,edge,{"after":HOLE},True,False)
            body=plan.body
            gp=p.arg(target.node,"type_parameters")
            if gp is not None:
                generics=[j.fs.text(p.arg(n,"name")) for n in gp.named_children if n.type in
                          ("type_parameter","const_parameter") and p.arg(n,"name") is not None]
                if generics:
                    head=target.name+"::<"+", ".join(generics)+">("
                    body=body.replace(call,call.replace(target.name+"(",head,1),1)
            before,after=body.split(HOLE)
            alias=induction.rank.aliases(target,edge)
            bindings=tuple((alias[k],target.params[k]) for k,_ in edge.changes)
            facts=(*self.ev.givens,edge.guard,*posts)
            yield Branch(root.goal,before,after,facts,bindings,("induction:"+edge.unfold,),edge.rank)

    def matches(self, branch):
        goal=j.parse_formula(branch.goal)
        if goal is None:
            return
        env={**self.ev.target.params,**dict(branch.bind)}
        context=join.positive_facts(self.ev.cat,self.ev.target,branch.facts)
        known={key(f.text) for f in context}
        bank=join.table(context)
        seen=set()
        options=[]
        for pos,term in enumerate(j.subterms(goal)):
            shape=j.form(term)
            for rule,pattern,rhs in self.index.get(shape[0],()):
                if pos and rhs is None:
                    continue
                seed=join.unify(pattern,term,rule.variables,{})
                if seed is None:
                    continue
                # Reject unrelated library collection constructors before allocating beam slots.
                if rule.decl.library:
                    wrong=False
                    for name,value in seed.items():
                        typ=rule.decl.params.get(name,"")
                        family=type_head(typ)
                        if "<" in typ and family in ("Set","Seq","Map","Multiset","IMap","ISet"):
                            families=visible_types(value,env)
                            if families and family not in families:
                                wrong=True
                                break
                    if wrong:
                        continue
                bindings=[(seed,())] if set(seed)==set(rule.variables) else join.joins(rule,seed,bank)
                completed=[]
                for m,_ in bindings[:4]:
                    missing=set(rule.variables)-m.keys()
                    if len(missing)==1:
                        name=next(iter(missing))
                        typ=rule.decl.params.get(name)
                        if typ:
                            completed.extend({**m,name:k} for k,v in list(env.items()) if v==typ)
                    elif not missing:
                        completed.append(m)
                    elif len(missing)==2:
                        completed.extend(bounds(rule,m,missing,context))
                for m in completed[:8]:
                    if set(m)!=set(rule.variables):
                        continue
                    try:
                        needs=[printed(q,m) for q in rule.pre]
                        if rhs is not None:
                            replacement=printed(rhs,m)
                            # Let Verus infer binders introduced by polymorphic library statements.
                            for var in rule.decl.generics:
                                replacement=re.sub(r"(:\s*)"+re.escape(var)+r"(?=\s*[,|])","",replacement)
                            a,b=term.start_byte-goal.start_byte,term.end_byte-goal.start_byte
                            needs.append((goal.text[:a]+b"("+replacement.encode()+b")"+goal.text[b:]).decode())
                    except ValueError:
                        continue
                    open_goals=tuple(dict.fromkeys(n for n in needs if key(n) not in known))
                    if any(len(n)>700 or key(n)==key(branch.goal) for n in open_goals):
                        continue
                    call=join.call(self.ev.cat,self.ev.target,rule,m)
                    identity=(call,tuple(map(key,open_goals)))
                    if identity in seen or call in branch.rules:
                        continue
                    seen.add(identity)
                    for focus in open_goals or ("true",):
                        others=[n for n in open_goals if n!=focus]
                        exposed=()
                        if rhs is None and pattern!=rule.post:
                            try:
                                exposed=(proof.claim(printed(rule.post,m)),)
                            except ValueError:
                                continue
                        tail="\n".join([*(proof.claim(n) for n in others),call,*exposed,proof.claim(branch.goal)])
                        frame=proof.claim(focus,HOLE)+"\n"+tail if focus!="true" else HOLE+"\n"+tail
                        score=(len(open_goals),pos!=0,rule.decl.library,sum(map(len,open_goals)))
                        options.append((score,branch.descend(focus,frame,call)))
        for _,child in sorted(options,key=lambda v:v[0])[:6]:
            yield child

    def children(self, branch):
        node=j.parse_formula(branch.goal)
        if node is None:
            return
        n=p.unwrap(node)
        first=next(iter(j.split(n)),None)
        if first and (first[0] or first[1]) and not first[0].keys() & (self.ev.target.params.keys()|dict(branch.bind).keys()):
            bind,guards,atom=first
            scope=join.partial.Scope(j.fs.text(atom),tuple(map(j.fs.text,guards)),tuple(bind.items()))
            yield branch.descend(scope.goal,scope.wrap(HOLE)+"\n"+proof.claim(branch.goal),
                                 "introduce",scope.guards,scope.bind)
        eq=p.binary(n,"==")
        if eq and "extensionality" not in branch.rules:
            left,right=map(j.fs.text,eq)
            subgoal="("+left+") =~= ("+right+")"
            yield branch.descend(subgoal,proof.claim(subgoal,HOLE),"extensionality")
        yield from self.matches(branch)

    def explore(self, expired):
        parents=deque(self.roots())
        seen=set()
        result=[]
        def retain(branch):
            identity=(key(branch.goal),branch.prefix,branch.suffix,branch.measure)
            if identity not in seen:
                seen.add(identity)
                result.append(branch)
                parents.append(branch)
        for branch in self.recurrence():
            retain(branch)
        while parents and len(result)<WIDTH and not expired():
            branch=parents.popleft()
            if len(branch.rules)>=DEPTH or branch.goal=="true":
                continue
            for child in self.children(branch):
                if len(result)>=WIDTH:
                    break
                retain(child)
        return result

    def fills(self,branch,constraint=""):
        yield ""
        state=proof.State(branch.goal,branch.facts,branch.bind)
        if constraint:
            n=j.parse_formula(constraint)
            if n is None:
                return
            # The model proposes an intermediate formula; enumerate its producers and its consumers.
            producer=self.ev.touches(state.with_goal(constraint))
            consumer=self.ev.touches(proof.State(branch.goal,(*branch.facts,constraint),branch.bind))
            for left in ["",*producer[:2]]:
                for right in ["",*consumer[:2]]:
                    yield proof.claim(constraint,left)+"\n"+right
        else:
            words=proof.local.words(branch.goal)
            env=self.ev.target.params.keys()|dict(branch.bind).keys()
            if not words & env and any(d.mode=="spec" for w in words for d in self.ev.cat.byname.get(w,())):
                yield "assert({ "+branch.goal+" }) by (compute);"
            yield from self.ev.touches(state)[:2]

    def question(self,branches):
        lines=["Help discharge one local Verus premise. Supply an intermediate Boolean in a case fence, a "
               "witness term for an existential in a witness fence, or a short local proof in a derive fence. "
               "If two premises are shown, return the chosen ID in a cut fence."]
        for label,branch in branches.items():
            words=proof.local.words(branch.goal)
            facts=sorted(dict.fromkeys(branch.facts),key=lambda f:(-len(words & proof.local.words(f)),len(f)))
            local={**self.ev.target.params,**dict(branch.bind)}
            relevant=[f for f in facts if len(f)<=360 and words & proof.local.words(f)][:3]
            used=proof.local.words(" ".join([branch.goal,*relevant]))
            lines.extend([label+" prove "+branch.goal,"Variables "+", ".join(k+": "+v for k,v in local.items() if k in used),
                          *("Given "+f for f in relevant)])
            definitions=[e.text for e in self.ev.index.select(branch.goal,6,1800) if e.name in words
                         and "spec fn " in e.text and len(e.text)<=550]
            lines.extend(v for v in definitions[:2] if v not in lines)
        return "\n".join(lines)

    def witness(self,branch,value):
        term=proof.boolean(value)
        goal=j.parse_formula(branch.goal)
        n=p.unwrap(goal) if goal is not None else None
        if not term or n is None or n.type!="quantifier_expression" or not n.text.lstrip().startswith(b"exists"):
            return
        params=next((c for c in n.named_children if c.type=="closure_parameters"),None)
        bound=j.sr.parameters(params) if params else {}
        if len(bound)==1:
            try:
                yield proof.claim(printed(p.arg(n,"body"),{next(iter(bound)):term}))
            except ValueError:
                return
