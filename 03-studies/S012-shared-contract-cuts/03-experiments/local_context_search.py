"""Match contract observations against the facts, eigenvariables and countercase of one sequent."""
from collections import defaultdict
from copy import copy
from dataclasses import dataclass
from functools import lru_cache
from itertools import islice

import observation_join as previous

search,p,w=previous.search,previous.p,previous.w
f=search.factors
fs,sr=f.fs,f.sr


def parts(text):
    node=fs.node(text)
    if node is not None and node.type=='big_and_expression':
        return [c for c in node.named_children if c.type not in sr.COMMENTS]
    if node is not None and (pair:=p.binary(node,'&&')):
        return [n for side in pair for n in parts(fs.text(side))]
    return [node] if node is not None else []


def observations(engine,d,node,variables=()):
    if node is None:
        return
    for n in previous.local_nodes(node):
        if n.type not in ('call_expression','index_expression','field_expression'):
            continue
        t=engine.normalize(w.term(n,variables),d)
        if search.interest(t) and w.weight(t)<=40 and not any(v[0].startswith('opaque:') for v in w.walkterm(t)):
            yield t,fs.text(n)


def quantified(node,prefix):
    if node is None or node.type!='quantifier_expression' or not node.text.lstrip().startswith(prefix):
        return None
    names=next((c for c in node.named_children if c.type=='closure_parameters'),None)
    bind=sr.parameters(names) if names is not None else {}
    if bind:
        return bind,p.arg(node,'body')
    return None


class Congruence:
    def __init__(self,terms,equalities):
        self.parent={v:v for t in terms for v in w.walkterm(t)}
        for a,b in equalities:
            self.merge(a,b)
        changed=True
        while changed:
            changed=False
            buckets={}
            for t in self.parent:
                key=(t[0],*(self.find(v) for v in t[1:]))
                other=buckets.setdefault(key,t)
                changed=self.merge(t,other) or changed

    def find(self,t):
        root=self.parent.get(t,t)
        while root!=self.parent.get(root,root):
            root=self.parent[root]
        if t in self.parent:
            self.parent[t]=root
        return root

    def merge(self,a,b):
        a,b=self.find(a),self.find(b)
        if a==b:
            return False
        lo,hi=sorted((a,b),key=lambda t:(w.weight(t),t))
        self.parent[hi]=lo
        return True


@dataclass(frozen=True)
class Step:
    call:str
    fact:str
    score:int


class Interfaces(previous.Interfaces):
    @lru_cache(maxsize=4096)
    def patterns_in_scope(self,rule):
        result=set(self.patterns[rule])
        for clause in search.ground.clauses(rule,'ensures'):
            q=quantified(p.unwrap(clause),b'forall')
            if q:
                names,body=q
                result.update(t for t,_ in observations(self,rule,body,set(rule.params)|set(names)))
        return sorted(result,key=lambda t:(-w.weight(t),t))


def scope_sites(cat,d,trigger=f.trigger):
    """Keep the public surface before opening definitions; introduce each universal in its own scope."""
    focus=fs.Focus(cat,d)
    clauses=search.ground.clauses(d,'ensures')
    focus.used.update(sr.words(' '.join(fs.text(n) for n in clauses))|set(d.params))
    result=[]
    def split(text,bind,guards,depth):
        n=fs.node(text)
        if not n or depth>8 or len(result)>=8:
            return
        if q:=quantified(n,b'forall'):
            old,body=q
            fresh={name:focus.fresh() for name in old}
            split(sr.render(body,fresh),{**bind,**{fresh[k]:v for k,v in old.items()}},guards,depth+1)
        elif pair:=p.binary(n,'==>'):
            split(fs.text(pair[1]),bind,[*guards,f.clean(fs.text(pair[0]))],depth+1)
        elif n.type=='big_and_expression' or p.binary(n,'&&'):
            for child in parts(text):
                split(fs.text(child),bind,guards,depth+1)
        else:
            fac=dict(goal=f.clean(text),guards=guards,bind=bind)
            fac['trigger']=trigger(fac)
            result.append(fac)
    for n in clauses:
        split(fs.text(n),{},[],0)
    return result


def local_groups(engine,d,base,fac):
    local=copy(base)
    local.nodes=dict(base.nodes)
    local.types=dict(base.types)
    local.cache={}
    for k,ty in fac['bind'].items():
        local.nodes[(k,)]=k
        local.types[(k,)]=ty
    premises=[fs.text(n) for n in search.ground.clauses(d,'requires')]+fac['guards']
    equalities=[]
    terms={}
    schemas=[]
    goal=fs.node(fac['goal'])
    witness=quantified(goal,b'exists')
    witness_patterns=list(observations(engine,d,witness[1],witness[0])) if witness else []
    def add(node,priority):
        for t,text in observations(engine,d,node):
            terms[t]=max(terms.get(t,0),priority)
            local.nodes.setdefault(t,text)
            local.types.setdefault(t,engine.ty(t,d))
    for text in premises:
        for n in parts(text):
            add(n,2)
            v=engine.normalize(w.term(n),d)
            if v[0]=='==':
                equalities.append(v[1:])
            if q:=quantified(n,b'forall'):
                schemas.append(q)
    add(goal,4)
    if goal is not None:
        v=engine.normalize(w.term(goal),d)
        if v[0]=='!=':
            equalities.append(v[1:])
    ordered=sorted(terms,key=lambda t:(-terms[t],w.weight(t),t))[:80]
    cc=Congruence([*ordered,*(t for eq in equalities for t in eq)],equalities)
    by_head=defaultdict(list)
    for t in ordered:
        by_head[t[0]].append(t)
    bins=defaultdict(dict)
    def register(t,call,fact,score):
        key=cc.find(t)
        record=Step(call,fact,score)
        prior=bins[key].get((call,fact))
        if not prior or score>prior.score:
            bins[key][call,fact]=record
    def render(t):
        return engine.render(t,d,local.nodes)
    for variables,body in schemas:
        for pat,_ in observations(engine,d,body,variables):
            for t in by_head[pat[0]]:
                env=search.concrete_match(pat,t)
                if env is not None and set(env)==set(variables):
                    try:
                        fact=fs.replace(body,{k:render(v) for k,v in env.items()})
                    except ValueError:
                        continue
                    register(t,'',f.clean(fact),8+terms[t])
    for rule in local.visible:
        patterns=engine.patterns_in_scope(rule)
        seeds={}
        for pat in patterns:
            for t in by_head[pat[0]]:
                env=search.concrete_match(pat,t)
                if env is None:
                    continue
                binding={k:v for k,v in env.items() if k in rule.params}
                for vals in local.bindings(rule,binding):
                    seeds.setdefault(vals,{})[t]=terms[t]+min(8,w.weight(pat))
        # For an existential demand an observed output can construct a witness
        # that does not occur anywhere in the target's ground terms.
        if witness and set(t[0] for t,_ in witness_patterns)&{v[0] for v in patterns}:
            for vals in local.bindings(rule,{}):
                seeds.setdefault(vals,{})
        for vals,hits in sorted(seeds.items(),key=lambda q:(-max(q[1].values(),default=0),q[0]))[:32]:
            c=local.call(rule,vals)
            if not c:
                continue
            code=c.guarded()
            for t,strength in hits.items():
                register(t,code,'',strength+int(len(hits)>1))
            if witness:
                names,body=witness
                actual=dict(zip(rule.params,vals))
                for source in patterns:
                    supplied=w.substitute(source,actual)
                    for pat,_ in witness_patterns:
                        env=search.concrete_match(pat,supplied)
                        if env is None or set(env)!=set(names):
                            continue
                        try:
                            fact=fs.replace(body,{k:render(v) for k,v in env.items()})
                        except ValueError:
                            continue
                        register(supplied,code,f.clean(fact),32)
    ordered_groups=[]
    for observation,entries in bins.items():
        batch=sorted(entries.values(),key=lambda x:(-x.score,len(x.call)+len(x.fact),x.call,x.fact))[:12]
        score=batch[0].score+min(4,len({x.call for x in batch if x.call}))
        try:
            label=render(observation)
        except ValueError:
            label=w.show(observation)
        ordered_groups.append((score,label,batch))
    return [(label,batch) for _,label,batch in sorted(ordered_groups,key=lambda q:(-q[0],len(q[1]),q[1]))[:8]]


def prepare(engine,d):
    if d is None or d.mode!='proof' or d.result or p.arg(d.node,'body') is None:
        return None
    space=f.build(engine.cat,d)
    if not space:
        return None
    base=previous.projection.Local(engine,d)
    sites=scope_sites(engine.cat,d)
    found=[]
    for fac in sites:
        groups=local_groups(engine,d,base,fac)
        if groups:
            found.append((fac,groups))
    if not found:
        return None
    pivot=max(range(len(found)),key=lambda i:len(found[i][1]))
    fac,groups=found[pivot]
    context=' '.join([*fac['guards'][-1:],fac['goal']])
    question=search.local_question(context,[label for label,_ in groups])
    if question:
        question=question.replace('facts to carry into the next lemma call','observations to instantiate in this local obligation')
    return dict(space=space,sites=found,pivot=pivot,groups=groups,question=question)


def programs(graph,selected=()):
    choices=list(dict.fromkeys([*selected,*range(len(graph['groups']))]))
    schedules=[(selected or [choices[0]],False),([choices[0]],True),
               (choices,False),*(([i],False) for i in choices), (choices,True)]
    seen=set()
    for indices,direct in schedules:
        def emit(part):
            snippets=[]
            calls=[]
            for i,(fac,groups) in enumerate(graph['sites']):
                ids=indices if i==graph['pivot'] else [0]
                steps=list(dict.fromkeys(step for j in ids for step in groups[j][1]))
                lines=[]
                for step in steps:
                    if step.call and part!='local':
                        lines.append(step.call)
                        calls.append(step.call)
                    if step.fact and part!='calls':
                        lines.append('assert('+step.fact+');')
                code='\n'.join(dict.fromkeys(lines))
                if direct and not fac['bind'] and not fac['guards']:
                    snippets.append(code)
                else:
                    snippets.append(f.wrap(fac,code))
            return f.restore(graph['space'],'\n'.join(snippets)),list(dict.fromkeys(calls))
        body,calls=emit('both')
        if body not in seen and len(body)<=110000:
            seen.add(body)
            yield dict(body=body,producer=emit('calls')[0],consumer=emit('local')[0],
                       calls=calls,edges=len(calls))
