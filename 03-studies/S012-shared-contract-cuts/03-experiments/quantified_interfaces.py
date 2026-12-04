"""Partially specialize visible proof contracts and reify their remaining arguments as local universal laws."""
from collections import Counter
from functools import lru_cache
import re

import path_induction as p
from scoped_relations import render, positive_scopes, introduced
from system_contracts import clauses, clean
from witness_index import flat


@lru_cache(maxsize=8192)
def heads(node):
    symbols=set()
    for n in p.rep.walk(node):
        if n.type=='call_expression':
            fn=p.arg(n,'function')
            if fn.type=='field_expression':
                symbols.add(flat(p.arg(fn,'field')))
            else:
                symbols.add(flat(fn).split('::<')[0].split('::')[-1])
        elif n.type=='field_expression':
            symbols.add(flat(p.arg(n,'field')))
        elif n.type=='index_expression':
            symbols.add('[]')
        elif n.type=='binary_expression':
            op=flat(p.arg(n,'operator'))
            if op in ('%','/','<<','>>','&','+','*','=~='):
                symbols.add(op)
    return symbols


def meaning(cat,decl,kind):
    root=set().union(*(heads(n) for n in clauses(decl,kind)))
    frontier=set(root)
    visited=set()
    expanded=set()
    for _ in range(2):
        more=set()
        for name in sorted(frontier-visited):
            visited.add(name)
            defs=[d for d in cat.byname.get(name,()) if not d.library and d.mode=='spec'
                  and (d.module==decl.module or (d.public and p.arg(d.node,'body') and re.search(r'\bopen\s+spec',p.header(d))))]
            local=[d for d in defs if d.owner==decl.owner and d.module==decl.module]
            defs=local or defs
            if len(defs)==1:
                body=p.arg(defs[0].node,'body')
                if body is not None and len(body.text)<=9000:
                    more.update(heads(body))
        expanded.update(more)
        frontier=more
    return root,root|expanded


def normalized(ty):
    return re.sub(r'\s+','',ty)


def infer_generics(d,t):
    env={k:k for k in d.generics if k in t.generics}
    for k,ty in d.params.items():
        if k not in t.params:
            continue
        xs=re.findall(r'\w+|[^\w\s]',ty)
        ys=re.findall(r'\w+|[^\w\s]',t.params[k])
        if len(xs)==len(ys) and all(a==b or a in d.generics for a,b in zip(xs,ys)):
            for a,b in zip(xs,ys):
                if a in d.generics:
                    if a in env and env[a]!=b:
                        return None
                    env[a]=b
    missing=[x for x in d.generics if x not in env]
    available=[x for x in t.generics if x not in env.values()]
    if len(missing)==len(available)==1:
        env[missing[0]]=available[0]
    return env if all(x in env for x in d.generics) else None


def instantiate(cat,t,d):
    if d is t or d.result or len(d.params)>12 or not clauses(d,'ensures'):
        return None
    path=cat.call_owner(d,t)
    if not path or ('self' in d.params and not ('self' in t.params and t.owner==d.owner)) or 'Self' in d.params.values() and d.owner!=t.owner:
        return None
    gen=infer_generics(d,t)
    if gen is None:
        return None
    if gen:
        path+='::<'+', '.join(gen[x] for x in d.generics)+'>'
    types={k:re.sub(r'\b\w+\b',lambda m:gen.get(m[0],m[0]),v) for k,v in d.params.items()}
    if any('tracked ' in v or '&mut' in normalized(v) for v in types.values()):
        return None
    fixed={}
    unnamed=[]
    for k,ty in types.items():
        opts=[x for x,v in t.params.items() if normalized(ty)==normalized(v)]
        if k in opts:
            fixed[k]=k
        elif len(opts)==1 and list(types.values()).count(ty)==1:
            fixed[k]=opts[0]
            unnamed.append(k)
    def emit(mapping):
        free=[k for k in types if k not in mapping]
        if len(free)>6 or any('&' in types[k] for k in free):
            return None
        if 'self' in free:
            return None
        env=dict(gen,**mapping)
        for i,k in enumerate(free):
            env[k]='qi_arg'+str(i)
        def code(n):
            # Strip original instantiation triggers when moving a formula into another quantifier.
            return re.sub(r'#\s*\[\s*trigger\s*\]','',render(n,env))
        try:
            pre=[code(n) for n in clauses(d,'requires')]
            post=[code(n) for n in clauses(d,'ensures')]
        except ValueError:
            return None
        call=path+'('+', '.join(env[k] for k in types)+');'
        if not free:
            guard=' && '.join('('+v+')' for v in pre)
            return (('if '+guard+' { '+call+' }') if guard else call,call)
        if 'Self' in ' '.join([*pre,*post]) and d.owner!=t.owner:
            return None
        bind=', '.join(env[k]+': '+types[k] for k in free)
        pre=' && '.join('('+x+')' for x in pre)
        post=' && '.join('('+x+')' for x in post)
        stmt='assert forall |'+bind+'| #![auto] '+(pre+' implies ' if pre else '')+post+' by { '+call+' }'
        return stmt,stmt
    primary=emit(fixed)
    relaxed=emit({k:v for k,v in fixed.items() if k=='self' or (k not in unnamed and len(fixed)>1)})
    if not primary and not relaxed:
        return None
    primary=primary or relaxed
    return dict(law=primary[0],direct=primary[1],relaxed=(relaxed or primary)[0],bound=len(fixed),arity=len(types))


def extensional(t):
    lines=[]
    for n in clauses(t,'ensures'):
        sides=next((v for op in ('==','===') if (v:=p.binary(n,op))),None)
        if sides:
            a,b=map(lambda x:clean(p.txt(x)),sides)
            lines.append('assert(('+a+') =~= ('+b+'));')
    # q(i) == r(i) or (x.f)(i) == (y.f)(i) exposes an extensional function-field boundary.
    for n in clauses(t,'requires'):
        if n.type!='quantifier_expression':
            continue
        b=p.arg(n,'body')
        sides=p.binary(b,'==')
        if sides and all(x.type=='call_expression' for x in sides):
            a,c=sides
            if flat(p.arg(a,'arguments'))==flat(p.arg(c,'arguments')):
                x,y=(clean(p.txt(p.arg(f,'function'))) for f in sides)
                if x!=y:
                    lines.append('assert(('+x+') =~= ('+y+'));')
    return list(dict.fromkeys(lines))[:5]


def compile_space(cat,t):
    if not t or t.mode not in ('proof','exec'):
        return None
    esc=extensional(t)
    universals=positive_scopes(cat,t,'ensures')[:3]
    observer=[introduced(q,'') for q in universals]
    goal,visible=meaning(cat,t,'ensures')
    given,given_closure=meaning(cat,t,'requires')
    locals_=[d for d in cat.rules if not d.library and d is not t]
    available=[]
    frequency=Counter()
    for d in locals_:
        post=set().union(*(heads(n) for n in clauses(d,'ensures')))
        pre=set().union(*(heads(n) for n in clauses(d,'requires')))
        if post:
            available.append((d,pre,post))
            frequency.update(post)
    def weight(xs):
        return sum(1/(1+frequency[x])**0.5 for x in sorted(xs))
    hs={}
    for d,pre,post in available:
        overlap=post&visible
        if not overlap:
            continue
        features=instantiate(cat,t,d)
        if not features:
            continue
        score=5*weight(post&goal)+2*weight(overlap)+weight(pre&given_closure)+0.3*features['bound']
        label=min((clean(p.txt(n)) for n in clauses(d,'ensures')),key=len)
        hs[d.key]=dict(**features,post=sorted(post),pre=sorted(pre),score=score,label=label)
    ranked=sorted(hs,key=lambda k:(-hs[k]['score'],k))[:24]
    # Greedy maximum coverage over observable postcondition symbols. Tie-break by native relevance.
    uncovered=set(visible)
    ordered=[]
    while ranked and len(ordered)<12:
        k=max(ranked,key=lambda x:(weight(set(hs[x]['post'])&uncovered),hs[x]['score'],-ranked.index(x)))
        ordered.append(k)
        uncovered.difference_update(hs[k]['post'])
        ranked.remove(k)
    def wrap(lines):
        return '{\n'+'\n'.join(dict.fromkeys(lines))+'\n}' if lines else None
    def group(keys,style='law',extra=()):
        return wrap([*(hs[k][style] for k in keys),*extra])
    base=[]
    if esc:
        base.extend([wrap(esc),wrap(observer+esc)] if observer else [wrap(esc)])
    if ordered:
        base.extend([group(ordered,'direct'),group(ordered,'law',observer),
                     group(ordered[:4],'direct',esc),group(ordered[:3],'relaxed',observer+esc)])
    opts={}
    for k in ordered[:4]:
        need=set(hs[k]['pre'])-given
        providers=sorted((x for x in ordered if x!=k and set(hs[x]['post'])&need),
                         key=lambda x:(-weight(set(hs[x]['post'])&need),-hs[x]['score'],x))[:2]
        keys=[*providers,k]
        opts[k]=list(dict.fromkeys([group([k],'direct'),group(keys,'law',observer),group(keys,'relaxed',observer+esc)]))
    if not (base or opts):
        return None
    goals=[clean(p.txt(n)) for n in clauses(t,'ensures')]
    def short(text):
        return text if len(text)<=155 else text[:152]+'...'
    prompt='Choose a lemma to expose as a local universal rule. The engine fills missing arguments and adds its providers.\nGoal: '+short(min(goals,key=len,default=''))+'\n'
    for i,k in enumerate(opts):
        prompt+=f'{i}. '+k.split('::')[-1]+' | '+short(hs[k]['label'])+'\n'
    prompt+='Reply only {"pivot":NUMBER} or {"abstain":true}.'
    return dict(core=list(dict.fromkeys(b for b in base if b and len(b)<=80000)),
                family=dict(options=opts,default=ordered[0],order=list(opts),prompt=prompt) if opts else None,
                rules=len(hs),sites=len(universals),extensional=len(esc))
