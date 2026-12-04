"""Join two lemma postconditions on an instantiated specification observation in the caller."""
from collections import defaultdict
from itertools import islice

import projected_edge_trial as projection
from witness_search import local_nodes

search,p,w=projection.search,projection.p,projection.w


class Interfaces(projection.Interfaces):
    def __init__(self,cat):
        super().__init__(cat)
        self.patterns={}
        self.index=defaultdict(list)
        for d in self.rules:
            variables=set(d.params)
            patterns={}
            for clause in search.ground.clauses(d,'ensures'):
                for n in local_nodes(clause):
                    if n.type not in ('call_expression','index_expression','field_expression'):
                        continue
                    t=self.normalize(w.term(n,variables),d)
                    parts=list(w.walkterm(t))
                    if (not search.interest(t) or w.weight(t)>32 or
                        any(v[0].startswith('opaque:') for v in parts) or
                        not any(v[0].startswith('$') and v[0]!='$self' for v in parts)):
                        continue
                    patterns[t]=None
            self.patterns[d]=tuple(patterns)
            for t in patterns:
                self.index[t[0]].append((d,t))


def prepare(engine,d):
    if not d or d.mode!='proof' or d.result or p.arg(d.node,'body') is None:
        return None
    local=projection.Local(engine,d)
    sources=local.sources()
    # A postcondition subterm may be absent from the first-order atom representation (e.g. under matches).
    # Include seeds obtained by matching the observation itself against actual caller terms.
    ordered=dict(sources)
    for rule in local.visible:
        for pat in engine.patterns[rule]:
            for value in local.by_head.get(pat[0],()):
                env=search.concrete_match(pat,value)
                if not env:
                    continue
                for args in local.bindings(rule,env):
                    call=local.call(rule,args)
                    if call:
                        ordered.setdefault(call,local.priority(call))
    ranked=sorted(ordered,key=lambda c:(-local.priority(c),-ordered[c],c.raw))[:140]
    cases=defaultdict(dict)
    terms_in_goal={v for clause in search.ground.clauses(d,'ensures') for n in local_nodes(clause)
                   if n.type in ('call_expression','index_expression','field_expression','identifier')
                   for v in [engine.normalize(w.term(n),d)]}
    for first in ranked:
        env1=dict(zip(first.rule.params,first.values))
        for pat in engine.patterns[first.rule]:
            value=w.substitute(pat,env1)
            if w.weight(value)>45:
                continue
            overlap={v for v in w.walkterm(value) if v in terms_in_goal and search.interest(v)}
            if not overlap and not any(v in terms_in_goal and v[0]!='self' for v in w.walkterm(value)):
                continue
            for rule,other in engine.index[value[0]]:
                if rule is first.rule or rule not in local.visible:
                    continue
                env=search.concrete_match(other,value)
                if not env:
                    continue
                for args in local.bindings(rule,env):
                    second=local.call(rule,args)
                    if second is None:
                        continue
                    key=tuple(sorted((first.raw,second.raw)))
                    score=(sum(t in local.known for t in set(first.pre+second.pre)),
                           len(overlap),local.priority(first)+local.priority(second),
                           -w.weight(value))
                    item=cases[value].get(key)
                    if item is None or item[0]<score:
                        cases[value][key]=(score,first,second)
    def order(q):
        score,a,b=q
        return (*(-v for v in score),a.raw,b.raw)
    tables=sorted(((fact,sorted(group.values(),key=order)) for fact,group in cases.items()),
                  key=lambda q:(order(q[1][0]),q[0]))
    chosen=defaultdict(list)
    for fact,item in projection.interleave([[(fact,item) for item in group] for fact,group in tables],160):
        if len(chosen[fact])<12:
            chosen[fact].append(item[1:])
    families=dict(islice(chosen.items(),8))
    space=search.factors.build(engine.cat,d) if families else None
    if not space:
        return None
    labels=[]
    for t in families:
        try:
            label=engine.render(t,d,local.nodes)
        except ValueError:
            label=w.show(t)
        labels.append(label)
    clauses=search.ground.clauses(d,'ensures')
    clean=lambda n:search.ground.clean(p.txt(n))
    goal=' && '.join('('+clean(n)+')' for n in clauses)
    question=search.local_question(goal,labels)
    if question:
        question=question.replace('facts to carry into the next lemma call','observations whose two contracts can settle the goal')
    return dict(target=d,groups=list(families.values()),space=space,question=question,labels=labels,goal=goal,
                exits=[(tuple(map(clean,v)) if (v:=p.binary(n,'==>')) else (None,clean(n))) for n in clauses])


def programs(graph,selected=()):
    groups=graph['groups']
    order=list(dict.fromkeys([*selected,*range(len(groups))]))
    combined=[e for i in order for e in groups[i][:2]]
    plans=[('countercase',groups[i][:1]) for i in order[:1]]
    plans.extend([('countercase',groups[i]) for i in order[:2]])
    plans.extend([('countercase',combined),('direct',combined)])
    plans.extend([('countercase',groups[i]) for i in order])
    plans.extend([('direct',g[:1]) for g in groups])
    seen=set()
    for mode,edges in plans:
        def build(side):
            calls=[c.guarded() for a,b in edges for c in ((a,) if side=='first' else (b,) if side=='second' else (a,b))]
            body='\n'.join(dict.fromkeys(calls))
            if mode=='countercase':
                blocks=[]
                for guard,q in graph['exits']:
                    block='if !('+q+') {\n'+body+'\nassert(false);\n}'
                    blocks.append('if '+guard+' {\n'+block+'\n}' if guard else block)
                body='\n'.join(blocks)
            return search.factors.restore(graph['space'],body)
        body=build('both')
        if body not in seen and len(body)<=110000:
            seen.add(body)
            yield dict(body=body,producer=build('first'),consumer=build('second'),edges=len(edges),
                       calls=list(dict.fromkeys(c.raw for edge in edges for c in edge)))
