"""Search alternative proof decompositions and batch-certify their closed obligations."""
import re
import time

import observable_cuts as obs
from proof_factor_search import EMPTY, assembled, certificate, digest

f=obs.f
p=f.p


def point_facts(space,fac):
    n=f.fs.node(fac['goal'])
    if n is None:
        return ''
    lines=[]
    indices=[k for k,t in fac['bind'].items() if t in ('int','nat','usize')]
    for g in [*space['pre'],*fac['guards']]:
        ast=f.fs.node(g)
        sides=p.binary(ast,'==') if ast is not None else None
        if not sides:
            continue
        a,b=map(f.fs.text,sides)
        atoms=[v for v,ty in space['params'].items() if ty.startswith('Seq<')]
        if not all(set(atoms)&f.sr.words(v) for v in (a,b)):
            continue
        a,b='('+a+')','('+b+')'
        lines.append('assert('+a+'.len() == '+b+'.len());')
        for i in indices:
            lines.append('if 0 <= '+i+' < '+a+'.len() { assert('+a+'['+i+'] == '+b+'['+i+']); }')
    # A literal represented in both execution and specification has a finite observation domain.
    if len(indices)==1 and space['mode']=='exec':
        i=indices[0]
        cardinalities=[]
        for source in fac['slice']:
            if 'seq![' in source or ':= [' in source:
                for marker in ('seq![',':= ['):
                    if marker in source:
                        val=source.split(marker,1)[1].rsplit(']',1)[0]
                        count=len(obs.split_types(val.rstrip(', ')))
                        if 1<=count<=8:
                            cardinalities.append(count)
        if cardinalities:
            for j in range(min(cardinalities)):
                lines.append('if '+i+' == '+str(j)+' { assert(('+fac['goal']+')); }')
    return '\n'.join(dict.fromkeys(lines))


def search(graph,answers,check,limit,cost,max_checks):
    start=time.monotonic();charged=cost
    space=graph['space'];items=graph['items'];parents=graph['parents']
    receipts=[];cache={};certs=[];solved=set();origins=[]
    def left():
        return limit-charged-(time.monotonic()-start)
    def query(fac,fragments,label):
        body=assembled(space,fragments)
        fp=digest((f.wrap(fac) if fac else '')+'\0'+body)
        if fp in cache:
            return cache[fp]
        if left()<1 or len(receipts)>=(max_checks-1 if fac else max_checks) or len(body)>85000:
            return False
        v=check(fac,body,min(22,left()))
        ok=v['accepted'] and left()>=0
        receipts.append(dict(label=label,hash=fp,accepted=ok,timeout=v['timeout'],seconds=v['seconds']))
        cache[fp]=ok
        return ok

    def try_final(extra,label,stage):
        fragments=certs+extra
        if query(None,fragments,label):
            return dict(stage=stage,method=label,body=assembled(space,fragments),solved=sorted(solved),
                        origins=origins,checks=receipts,charged=limit-left())
        return None

    def support(i,stage):
        fac=items[i]['fac']
        base=point_facts(space,fac)
        plans=[EMPTY] if stage=='static' else answers.get(i,{}).get('plans',[])
        if stage=='model' and items[i]['role']=='root':
            owner=next((z for z in parents if z['root']==i),None)
            if owner:
                plans=[*plans,*owner['plans']]
        options=[]
        for plan in plans:
            options.append(certificate(space,fac,plan,extra=base))
            if plan!=EMPTY:
                options.append(certificate(space,fac,dict(plan,facts=[]),extra=base))
        if stage=='static' and fac['axes']:
            options.append(certificate(space,fac,dict(EMPTY,axis=0),extra=base))
        return list(dict.fromkeys(options))[:4]

    def batch(members,stage):
        if not members or left()<1:
            return
        fragments=[v for i,v in members]
        if len(members)==1:
            goal=items[members[0][0]]['fac']
        else:
            qs=[items[i]['key'] for i,_ in members]
            goal=dict(bind={},guards=[],goal=f.conjunction(qs))
        if query(goal,certs+fragments,stage+'/batch'+str(len(members))):
            ids=[i for i,_ in members]
            solved.update(ids);certs.extend(fragments)
            origins.append(dict(stage=stage,nodes=ids,roles=[items[i]['role'] for i in ids]))
        elif len(members)>1:
            mid=len(members)//2
            batch(members[:mid],stage);batch(members[mid:],stage)

    def bridges():
        out=[]
        for entry in parents:
            if entry['observation_ids'] and set(entry['observation_ids'])<=solved:
                out.extend((f.wrap(b,''),'') for b in entry['bridges'])
        return out

    for stage in ('static','model'):
        if stage=='model':
            charged+=sum(a['seconds'] for a in answers.values())
            if left()<1:
                break
        options=[support(i,stage) for i in range(len(items))]
        # Direct deployment tries complete pointwise certificates with all required reconstruction statements.
        direct=[]
        for e in parents:
            if e['observation_ids'] and all(options[i] for i in e['observation_ids']):
                direct.extend(options[i][0] for i in e['observation_ids'])
                direct.extend((f.wrap(b,''),'') for b in e['bridges'])
            elif options[e['root']]:
                direct.append(options[e['root']][0])
        win=try_final(direct,stage+'/pointwise',stage)
        if win:
            return win
        for role in ('observation','cut','root'):
            ids=[i for i,item in enumerate(items) if item['role']==role and i not in solved]
            for rank in range(2 if stage=='static' else 4):
                wave=[(i,options[i][rank]) for i in ids if i not in solved and len(options[i])>rank]
                for offset in range(0,len(wave),4):
                    batch(wave[offset:offset+4],stage)
            if solved:
                win=try_final(bridges(),stage+'/graph-'+role,stage)
                if win:
                    return win
            if left()<1 or len(receipts)>=max_checks-1:
                break
    return dict(stage=None,method=None,solved=sorted(solved),origins=origins,checks=receipts,charged=limit-left())
