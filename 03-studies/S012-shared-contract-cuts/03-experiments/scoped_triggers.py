"""Connect observation instantiation to a minimum variable cover and a typed one-hole equality."""
from itertools import combinations
import re

import focused_search as local
import focused_specs as fs
import scoped_relations as sr
import substitution_space as terms

p=fs.p


def prefix_attributes(body):
    attrs=[]
    rest=body.lstrip()
    while rest.startswith('#!['):
        depth=0
        end=None
        for i,c in enumerate(rest[2:],2):
            if c=='[':
                depth+=1
            elif c==']':
                depth-=1
                if depth==0:
                    end=i+1
                    break
        if end is None:
            break
        attrs.append(rest[:end])
        rest=rest[end:].lstrip()
    return attrs,rest


def trigger_covers(h, *, whole_calls=False):
    bound=set(h['bind'])
    _,body=prefix_attributes(h['body'])
    root=fs.node(body)
    atoms={}
    def visit(n):
        if n.type in sr.BINDERS:
            return
        parent=n.parent
        selector=(whole_calls and n.type=='field_expression' and parent is not None and
                  parent.type in ('call_expression','generic_function') and p.arg(parent,'function')==n)
        if n.type in ('call_expression','index_expression','field_expression') and not selector:
            v=fs.text(n)
            touched=sr.words(v)&bound
            if touched and len(v)<=260 and not any(c.type in sr.BINDERS for c in p.rep.walk(n)):
                atoms[v]=touched
        for c in n.named_children:
            visit(c)
    if root is not None:
        visit(root)
    short=sorted(atoms,key=lambda x:(-len(atoms[x]),len(x),x))[:20]
    covers=[]
    for size in range(1,min(len(bound),3)+1):
        for combo in combinations(short,size):
            members=[atoms[x] for x in combo]
            if set.union(*members)==bound and all(bound!=set().union(*(members[:i]+members[i+1:])) for i in range(size)):
                covers.append(combo)
        if len(covers)>=4:
            break
    covers.sort(key=lambda c:(len(c),sum(map(len,c)),c))
    return [list(c) for c in covers[:4]]


def binders(h):
    if h['kind']=='forall':
        yield h
    for c in h.get('children',[]):
        yield from binders(c)
    if 'child' in h:
        yield from binders(h['child'])


def disagreement(a,b):
    depth=0
    while a!=b and a[0]==b[0] and len(a)==len(b):
        diffs=[(x,y) for x,y in zip(a[1:],b[1:]) if x!=y]
        if len(diffs)!=1:
            break
        a,b=diffs[0]
        depth+=1
    return (a,b,depth) if depth and a!=b else None


def repairs(cat,t,leaf,s):
    known={**t.params,**leaf['bind']}
    target=fs.node(leaf['goal'])
    if target is None:
        return []
    goal_terms=dict(local.observations(target))
    options={}
    focus=fs.Focus(cat,t)
    focus.used.update(sr.words(' '.join(s['pre']+[leaf['goal']]))|set(known))
    for rule in leaf['rules']:
        for _,env in local.grounding(rule,leaf['goal'],leaf['guards'],known):
            claim=sr.substitute(rule['goal'],env)
            premise=fs.node(claim)
            offered=dict(local.observations(premise))
            for goal_tree in list(goal_terms)[:24]:
                for source in list(offered)[:24]:
                    pair=disagreement(goal_tree,source)
                    if not pair:
                        continue
                    lhs,rhs,dep=pair
                    a,b=goal_terms.get(lhs),offered.get(rhs)
                    if not a or not b or a==b or len(a)+len(b)>190:
                        continue
                    ty=known.get(a) or known.get(b)
                    if not ty or (a in known and b in known and known[a]!=known[b]):
                        continue
                    shared=sr.words(a)&sr.words(b)&known.keys()
                    if not shared and a in known and b in known:
                        continue
                    key=(a,b)
                    rank=4*bool(shared)+2*dep+int(bool(sr.words(a+' '+b)&leaf['bind'].keys()))-.01*(len(a)+len(b))
                    if key not in options or options[key][0]<rank:
                        options[key]=(rank,local.evidence(rule,env),ty)
    choices=[]
    for (a,b),(_,evidence,ty) in sorted(options.items(),key=lambda z:(-z[1][0],z[0]))[:3]:
        h=local.equality(a,b,ty,focus)
        choices.append(dict(a=a,b=b,ty=ty,proof=h,evidence=evidence))
    return choices


def build(cat,t,space=None):
    s=space if space is not None else local.build(cat,t)
    if not s:
        return None
    # Only annotate the copy constructed for this solver invocation.
    qs=[h for root in s['roots'] for h in binders(root)]
    if not qs:
        return None
    for q in qs:
        q['covers']=trigger_covers(q)
    leaf=s['leaves'][s['focus']]
    s['repairs']=repairs(cat,t,leaf,s)
    for opt in s['repairs']:
        for q in binders(opt['proof']):
            q['covers']=trigger_covers(q)
    candidates=[q for q in qs if set(q['bind'])<=set(leaf['bind']) and q['covers']]
    target=max(candidates,key=lambda q:(len(q['covers'])>1,qs.index(q)),default=None)
    s['trigger_focus']=list(target['bind']) if target else []
    s['trigger_options']=target['covers'] if target else []
    return s if s['repairs'] or any(q['covers'] for q in qs) else None


def question(s):
    if len(s['trigger_options'])<=1 and not s['repairs']:
        return None
    leaf=s['leaves'][s['focus']]
    lines=['Select up to two ways to connect this scoped goal to known observations. T is a trigger covering the bound variables; E is an optional equality to prove before applying the premise. Return {"plans":[{"T":0,"E":null}]}.',
           'Goal '+leaf['goal'],'Bound '+', '.join(s['trigger_focus'])]
    for v in leaf['guards'][-2:]:
        if len(v)<=240:
            lines.append('Here '+v)
    for r in leaf['rules'][:3]:
        if len(r['goal'])<270:
            lines.append('Premise yields '+r['goal'])
    for i,c in enumerate(s['trigger_options']):
        lines.append('T'+str(i)+' '+', '.join(c))
    for i,c in enumerate(s['repairs']):
        lines.append('E'+str(i)+' '+c['a']+' == '+c['b'])
    msg='\n'.join(lines)
    return msg if len(msg)<=1750 else None


def decode(s,reply):
    if not isinstance(reply,dict) or not isinstance(reply.get('plans'),list):
        return []
    plans=[]
    for v in reply['plans'][:2]:
        if not isinstance(v,dict):
            continue
        t=terms.number(v.get('T'),'T',len(s['trigger_options']))
        e=terms.number(v.get('E'),'E',len(s['repairs']))
        if t is not None or e is not None:
            plan=dict(trigger=t if t is not None else 0,repair=e)
            if plan not in plans:
                plans.append(plan)
    return plans


def quantifier(h,inner,choice):
    _,body=prefix_attributes(h['body'])
    covers=h.get('covers',[])
    attr='#![trigger '+', '.join(covers[min(choice,len(covers)-1)])+'] ' if covers else ''
    params=', '.join(k+(': '+v if v else '') for k,v in h['bind'].items())
    return 'assert forall |'+params+'| '+attr+'('+body+') by {\n'+inner+'\n}'


def equality_steps(h,emit):
    kind=h['kind']
    if kind=='and':
        return '\n'.join(equality_steps(c,emit) for c in h['children'])
    if kind=='ext':
        return equality_steps(h['child'],emit)+'\nassert(('+h['left']+') =~= ('+h['right']+'));'
    if kind=='forall':
        return emit(h,equality_steps(h['child'],emit))
    return 'assert(('+h['expr']+'));'


def packages(s,plans=None):
    if plans is None:
        plans=[dict(trigger=0,repair=None)]
        if s['repairs']:
            plans.append(dict(trigger=0,repair=0))
    for plan in plans:
        for general in (0,1):
            def emit(h,detail):
                c=plan['trigger'] if list(h['bind'])==s['trigger_focus'] else general
                return quantifier(h,detail,c)
            lines=[]
            if plan['repair'] is not None:
                r=s['repairs'][plan['repair']]
                lines=[*r['evidence'],equality_steps(r['proof'],emit),'assert(('+r['a']+') == ('+r['b']+'));']
            yield from local.packages(s,[dict(lines=lines,witness=None)],quantifier=emit,
                                      variants=[(0,False,False),(2,False,False),(6,False,False)])
