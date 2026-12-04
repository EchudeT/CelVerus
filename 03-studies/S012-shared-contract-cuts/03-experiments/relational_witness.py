"""Derive local witness terms from indexed observations and join assignments across public contracts."""
from collections import defaultdict
import re

import binding_closure as b
from witness_join import solutions

f,fs,p,sr=b.f,b.fs,b.p,b.sr


def atoms(n):
    if n is None:return []
    both=p.binary(n,'&&')
    if both or n.type=='big_and_expression':
        return [z for v in (both or n.named_children) for z in atoms(v)]
    return [n]


def mark(node):
    n=p.unwrap(node)
    if n.type=='call_expression':
        fn=p.arg(n,'function')
        return ('call',fs.text(p.arg(fn,'field') if fn.type=='field_expression' else fn))
    return (n.type,tuple(k.type for k in n.children if not k.is_named))


def match(pattern,value,variables,env):
    pattern=p.unwrap(pattern);value=p.unwrap(value)
    if pattern.type=='identifier' and fs.text(pattern) in variables:
        k=fs.text(pattern);v=fs.text(value)
        if k in env:return b.key(env[k])==b.key(v)
        env[k]=v
        return True
    if pattern.type!=value.type:return False
    if not pattern.child_count:return pattern.text==value.text
    aa=[x for x in pattern.children if x.type not in sr.COMMENTS and x.type!=',']
    bb=[x for x in value.children if x.type not in sr.COMMENTS and x.type!=',']
    return len(aa)==len(bb) and all(match(x,y,variables,env) for x,y in zip(aa,bb))


def term(n,env):
    return fs.replace(n,env)


def tables(rule,anchors,pool):
    evidence=[]
    for n in atoms(fs.node(f.clean(rule['antecedent']))) if rule['antecedent'] else ():
        cols=tuple(k for k in rule['bind'] if k in sr.words(fs.text(n)))
        if not cols:continue
        rows=[]
        for v in anchors.get(mark(n),()):
            env={}
            if match(n,v,set(cols),env) and all(k in env for k in cols):
                if all(env[k] in pool and b.compatible(pool[env[k]],rule['bind'][k]) for k in cols):
                    rows.append(tuple(env[k] for k in cols))
        if rows:evidence.append((cols,rows))
    return evidence


def substitutions(rule,anchors,pool,width):
    domain=[]
    for k,ty in rule['bind'].items():
        rows=[(v,) for v,vt in pool.items() if b.compatible(vt,ty)]
        domain.append(((k,),rows))
    return solutions(tables(rule,anchors,pool)+domain,width)


def anchor_index(forms):
    idx=defaultdict(list);seen=set()
    for raw in forms:
        for n in atoms(fs.node(f.clean(raw))):
            key=b.key(fs.text(n))
            if key not in seen:
                idx[mark(n)].append(n);seen.add(key)
    return idx


def indexed(n,types,env):
    if n.type!='index_expression' or len(n.named_children)!=2:return None
    col,key=n.named_children
    ty=types.infer(fs.text(col),env)
    if ty.startswith('Seq<') or col.type=='view_expression':
        return 'seq',col,key
    if ty.startswith(('Map<','IMap<')):
        return 'map',col,key
    return None


def accesses(leaf,types):
    scope=leaf['scope'];fac=leaf['fac'];forms=[fac['goal'],*fac['guards']]
    rs=leaf['rules']
    anchors=anchor_index(forms+leaf['pre'])
    seen={}
    def save(kind,c,k,element_type,rank):
        if len(c)+len(k)>250:return
        token=(kind,b.key(c),b.key(k))
        if token not in seen or rank>seen[token][-1]:seen[token]=(kind,c,k,element_type,rank)
    for raw in forms:
        root=fs.node(raw)
        if root is None:continue
        for n in b.scopes(root):
            obs=indexed(n,types,scope)
            if obs:
                kind,c,k=obs
                free=sr.words(fs.text(n))&set(scope)
                if free and not any(a.type in sr.BINDERS for a in [n.parent] if a is not None):
                    save(kind,fs.text(c),fs.text(k),types.infer(fs.text(n),scope),9)
            if n.type=='call_expression':
                fn=p.arg(n,'function')
                if fn.type=='field_expression' and fs.text(p.arg(fn,'field'))=='contains':
                    obj=p.arg(fn,'value')
                    if obj.type=='call_expression':
                        head=p.arg(obj,'function'); aa=p.arg(n,'arguments').named_children
                        if head.type=='field_expression' and fs.text(p.arg(head,'field'))=='dom' and len(aa)==1:
                            c=fs.text(p.arg(head,'value'));k=fs.text(aa[0])
                            if k in scope:
                                save('map',c,k,types.infer(c+'['+k+']',scope),12)
    focus=sr.words(' '.join(forms))
    for r in rs:
        full={**scope,**r['bind']};n=fs.node(r['conclusion'])
        if n is None:continue
        for v in p.rep.walk(n):
            obs=indexed(v,types,full)
            if not obs or obs[0]!='seq':continue
            kind,c,k=obs
            ty=types.infer(fs.text(v),full)
            if not ty and v.parent is not None:
                equal=p.binary(v.parent,'==') or p.binary(v.parent,'===')
                if equal:
                    other=equal[1] if equal[0]==v else equal[0]
                    ty=types.infer(fs.text(other),full)
            slot={x:r['bind'][x] for x in r['bind'] if x in sr.words(fs.text(v))}
            if not slot:continue
            for env in substitutions(dict(r,bind=slot),anchors,scope,28):
                col=term(c,env);key=term(k,env)
                if len(key)>110:continue
                rank=len(sr.words(col+' '+key)&focus)
                if not key.isnumeric():rank+=2
                save(kind,col,key,ty,rank)
    return sorted(seen.values(),key=lambda v:-v[-1])[:18]


def options(leaf,types):
    groups=defaultdict(list)
    for kind,c,k,ty,_ in accesses(leaf,types):
        for off in ((0,-1,1) if kind=='seq' else (0,)):
            pos=k if off==0 else '('+k+')'+(' + 1' if off>0 else ' - 1')
            value='('+c+')['+pos+']'
            if (value,ty,c,pos) not in groups[kind,off]:
                groups[kind,off].append((value,ty,c,pos))
    return {name:rows[:10] for name,rows in groups.items()}


def prepare(cat,target,masked=False):
    g=b.prepare(cat,target,masked)
    if not g:return None
    types=b.TermTypes(cat,target);any_leaf=False
    for l in g['leaves']:
        l['pre']=g['space']['pre'];l['groups']=options(l,types)
        any_leaf|=bool(l['groups'])
        ls=list(l['groups'])
        q=['Choose up to TWO observation families for one local goal. Reply {"pick":[0,1]}.',
           'Goal '+l['fac']['goal'][:450]]
        if l['fac']['guards']:q.append('Given '+f.conjunction(l['fac']['guards'])[:340])
        for i,(kind,off) in enumerate(ls):
            vals=l['groups'][kind,off]
            q.append(str(i)+' '+kind+' index shift '+str(off)+' e.g. '+vals[0][0])
        q='\n'.join(q)
        l['q']=q if len(ls)>1 and len(q)<=1650 else None
    return g if any_leaf else None


def fragment(l,rows,width):
    fac=l['fac'];pool=dict(l['scope']);idx=anchor_index([*l['pre'],*fac['guards'],fac['goal']])
    hints=[];facts=[];paths=[];start=list(pool)
    nb=0
    for (kind,_),values in rows:
        for v,ty,c,k in values:
            alias='local_witness_'+str(nb);nb+=1
            while alias in pool or alias in sr.words(' '.join([*l['pre'],fac['goal'],*fac['guards']])):
                alias+='_'
            hints.append('let '+alias+' = '+v+';')
            pool[alias]=ty
            if kind=='seq':
                hints.append('if 0 <= ('+k+') < ('+c+').len() { assert(('+c+').contains('+alias+')); }')
            else:
                hints.append('if ('+c+').dom().contains('+k+') { assert(('+c+').contains_pair('+k+', '+alias+')); }')
    # Round one follows exact local antecedent matches. Round two includes every assignment
    # inside the same finite domain, to cover facts the native solver establishes implicitly.
    for index in (idx,{}):
        per=[]
        for r in l['rules']:
            paths.extend(r['path'])
            antecedent=fs.node(f.clean(r['antecedent'])) if r['antecedent'] else None
            conclusion=fs.node(f.clean(r['conclusion']))
            if conclusion is None:continue
            lines=[]
            for env in substitutions(r,index,pool,width):
                g=term(antecedent,env) if antecedent else ''
                claim=term(conclusion,env)
                prop='('+g+') ==> ('+claim+')' if g else claim
                lines.append('assert(('+prop+'));')
            per.append(lines)
        for pos in range(width):
            facts.extend(ls[pos] for ls in per if pos<len(ls))
    exists=fs.node(fac['goal'])
    if exists is not None and exists.type=='quantifier_expression' and exists.text.lstrip().startswith(b'exists'):
        pars=sr.parameters(next(c for c in exists.named_children if c.type=='closure_parameters'))
        if len(pars)==1:
            k=next(iter(pars))
            for v in list(pool)[len(start):]:
                cond=term(p.arg(exists,'body'),{k:v})
                facts.append('if ('+cond+') { assert(('+fac['goal']+')); }')
    return f.wrap(fac,'\n'.join(dict.fromkeys(['assert(('+v+'));' for v in paths]+hints+facts)))


def families(g,plans):
    for mode in ('zero','all','minus','plus'):
        choices=[]
        for i,l in enumerate(g['leaves']):
            options=list(l['groups'])
            picks=plans.get(i,[])
            selected=[options[j] for j in picks if type(j) is int and 0<=j<len(options)]
            if selected: keys=selected
            else:
                if mode=='zero':keys=[k for k in options if k[1]==0]
                elif mode=='all':keys=options
                else:keys=[k for k in options if k[1]==(-1 if mode=='minus' else 1)]
            choices.append(keys)
        if any(choices):yield choices


def candidates(g,plans):
    seen=set();cache={}
    for count,width in ((2,20),(5,42),(9,64)):
        for choices in families(g,plans):
            key=(tuple(map(tuple,choices)),count,width)
            if key in seen:continue
            seen.add(key)
            parts=[]
            for i,(l,ks) in enumerate(zip(g['leaves'],choices)):
                token=(i,tuple(ks),count,width)
                if token not in cache:
                    cache[token]=fragment(l,[(k,l['groups'][k][:count]) for k in ks],width)
                parts.append(cache[token])
            if sum(map(len,parts))<240000:
                yield f.restore(g['space'],'\n'.join(parts+g['bridges']))
