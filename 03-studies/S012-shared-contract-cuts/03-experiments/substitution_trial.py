"""Paired source-only substitution search on the fixed extracted files and a masked crate."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import argparse
import json
import re
import subprocess
import time

import observer_trial as old
import substitution_space as u

sc=old.sc
read,dump=old.read,old.dump
RUN=sc.p.STUDY/'04-results/20261120-008'
OUT=RUN/'01-outputs'


def prepare(group):
    base=read(old.OUT/(group+'-spaces.json'))
    def make(cat,t,k):
        tick=time.monotonic()
        s=u.build(cat,t,base[k])
        if s:
            s['question']=u.question(s)
            s['prepare_seconds']=time.monotonic()-tick
        return s
    if group=='cortenmm':
        with sc.masked_project():
            cat=sc.Catalog('cortenmm')
            table={m['id']:make(cat,cat.target_by_pos[m['file'],m['line'],m['name']],m['id']) for m in cat.tasks}
        before={**read(old.prior.REV_BASE),**read(old.prior.OUT/'cortenmm-additions.json')}
        eligible=sorted((k for k,s in table.items() if s and k not in before),
                        key=lambda k:(-len(table[k]['spaces'][table[k]['focus']]['rules']),sha256(k.encode()).hexdigest()))[:18]
    else:
        table={}
        eligible=[]
        for row in old.rows(group):
            k=row['task']
            raw=sc.source(row,'development' if group=='development' else 'holdout')
            tick=time.monotonic()
            cat=sc.Catalog.from_extracted(raw,sc.ext.LIBRARY)
            table[k]=make(cat,sc.ext.target_of(cat,row),k)
            if table[k]:
                table[k]['prepare_seconds']=time.monotonic()-tick
            if group!='development' or not old.incoming_dev(row)[0]:
                eligible.append(k)
    strata={}
    for k in eligible:
        s=table[k]
        if s and s['question']:
            o=s['spaces'][s['focus']]
            if len(o['rules'])>1 or o['quant']:
                key=k.split('#')[0] if group=='cortenmm' else k.split('__')[0]
                strata.setdefault(key,[]).append((-len(o['quant']),-len(o['rules']),sha256(k.encode()).hexdigest(),k))
    groups=[sorted(strata[k]) for k in sorted(strata)]
    order=[g[i][-1] for i in range(max(map(len,groups),default=0)) for g in groups if i<len(g)]
    cap={'development':36,'new':10,'cortenmm':6}[group]
    dump(OUT/(group+'-spaces.json'),table)
    dump(OUT/(group+'-allocation.json'),dict(jobs=eligible,questions=order[:cap]))
    print(group,'tables',sum(bool(s) for s in table.values()),'model',len(order[:cap]),flush=True)


def receipt(group,k):
    return OUT/(group+'-answers')/(sha256(k.encode()).hexdigest()[:24]+'.json')


def ask(group):
    table=read(OUT/(group+'-spaces.json'))
    allocation=read(OUT/(group+'-allocation.json'))
    (OUT/(group+'-answers')).mkdir(exist_ok=True)
    def query(k):
        dest=receipt(group,k)
        if dest.exists():
            return
        s=table[k]
        tick=time.monotonic()
        rec=dict(task=k,plans=[])
        try:
            r=sc.ext.pivot_search.api.call(sc.ext.MODEL,[dict(role='user',content=s['question'])],3200,'low',100)
            rec['response']={a:r.get(a) for a in ('returned_model','status','text','usage','incomplete_details')}
            if r['status']=='completed' and r['returned_model']==sc.ext.MODEL:
                rec['plans']=u.decode(s,u.payload(r['text']))
            rec['status']='valid' if rec['plans'] else 'no_valid_plan'
        except Exception as e:
            rec.update(status='service',error=type(e).__name__)
        rec['seconds']=time.monotonic()-tick
        dump(dest,rec)
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(query,allocation['questions']))
    print(group,'answers',len(allocation['questions']),flush=True)


def recovered(group,k,base):
    answer=old.answer(group,k)
    reply=answer.get('response',{})
    if answer['plans'] or reply.get('status')!='completed' or reply.get('returned_model')!=sc.ext.MODEL:
        return []
    obj=u.payload(reply['text'])
    if not isinstance(obj,dict) or not isinstance(obj.get('plans'),list):
        return []
    for v in obj['plans'][:2]:
        if not isinstance(v,dict) or not isinstance(v.get('L'),list):
            continue
        norm=[]
        for label in v['L']:
            i=u.number(label,'L',len(base['rules']))
            if i is None and isinstance(label,str):
                matches=[j for j,r in enumerate(base['rules']) if r['name'].split('::')[-1]==label]
                i=matches[0] if len(matches)==1 else label
            norm.append(i)
        v['L']=norm
    return old.h.decode(base,obj)


def schedules(group,k,base,s,answer):
    again=recovered(group,k,base) if base else []
    if again:
        yield 'recovered_model',old.h.compile_plans(base,again)
    if s:
        yield 'aligned_static',u.packages(s,u.static_plans(s))
        if answer['plans']:
            yield 'aligned_model',u.packages(s,answer['plans'])


def verify(group):
    table=read(OUT/(group+'-spaces.json'))
    base=read(old.OUT/(group+'-spaces.json'))
    folder=OUT/group
    folder.mkdir(exist_ok=True)
    def solve(row):
        k=row['task']
        dest=folder/(k+'.json')
        if dest.exists():
            return read(dest)
        prior=read(old.OUT/group/(k+'.json'))
        rec=dict(task=k,group=row['group'],previous=prior['within_budget'],stage=None,checks=[])
        s=table[k]
        elapsed=prior['seconds']+(s or {}).get('prepare_seconds',0)
        if not rec['previous']:
            raw=sc.source(row,'development' if group=='development' else 'holdout')
            full=raw.decode()
            reply=read(receipt(group,k)) if receipt(group,k).exists() else dict(plans=[],seconds=0)
            elapsed+=reply['seconds']
            limit=1200 if group=='development' else 300
            seen={c['sha256'] for c in prior['checks'] if 'sha256' in c and not c['timeout']}
            outer=time.monotonic()
            for stage,bodies in schedules(group,k,base[k],s,reply):
                for body in bodies:
                    digest=sha256(body.encode()).hexdigest()
                    if digest in seen:
                        continue
                    left=limit-elapsed-(time.monotonic()-outer)
                    if left<1:
                        break
                    seen.add(digest)
                    lo,hi=base[k]['region']
                    modified=(raw[:lo]+body.encode()+raw[hi:]).decode()
                    native=sc.ext.verify_one(full,modified,min(left,35))
                    rec['checks'].append(dict(sha256=digest,stage=stage,**native))
                    if native['accepted'] and time.monotonic()-outer+elapsed<=limit:
                        rec.update(stage=stage,body=body,region=[lo,hi])
                        break
                if rec['stage']:
                    break
            elapsed+=time.monotonic()-outer
            if rec['stage']:
                rec['replay']=sc.ext.verify_one(full,modified,90)
                assert rec['replay']['accepted']
        rec.update(accepted=bool(rec['previous'] or rec['stage']),seconds=elapsed)
        dump(dest,rec)
        return rec
    with ThreadPoolExecutor(max_workers=3) as pool:
        records=list(pool.map(solve,old.rows(group)))
    print(group,len(records),sum(r['accepted'] for r in records),flush=True)


def repository():
    sc.p.rep.environment()
    group='cortenmm'
    table=read(OUT/(group+'-spaces.json'))
    base=read(old.OUT/(group+'-spaces.json'))
    prior={**read(old.prior.REV_BASE),**read(old.prior.OUT/'cortenmm-additions.json'),**read(old.OUT/'cortenmm-additions.json')}
    jobs=[k for k in read(OUT/(group+'-allocation.json'))['jobs'] if k not in prior]
    (OUT/group).mkdir(exist_ok=True)
    meta={m['id']:m for m in sc.inventory(group)}
    def one(k):
        path=OUT/group/(sha256(k.encode()).hexdigest()[:24]+'.json')
        if path.exists():
            return read(path)
        reply=read(receipt(group,k)) if receipt(group,k).exists() else dict(plans=[])
        r=dict(task=k,body=None,checks=[])
        with sc.scratch() as tmp:
            work=Path(tmp)
            sc.copy_source(work)
            seen=set()
            for stage,bodies in schedules(group,k,base[k],table[k],reply):
                for b in dict.fromkeys(bodies[:2]+bodies[-2:]):
                    if b in seen:
                        continue
                    seen.add(b)
                    sc.install(work,sc.p.SRC,{k:b},meta)
                    try:
                        out=sc.p.verify(work,meta[k]['file'],meta[k]['name'],timeout=45)
                    except subprocess.TimeoutExpired:
                        out=dict(verified=False,summary='timeout')
                    r['checks'].append(dict(stage=stage,verified=out['verified'],summary=out['summary']))
                    if out['verified']:
                        r.update(body=b,stage=stage)
                        break
                if r['body']:
                    break
        dump(path,r)
        return r
    with ThreadPoolExecutor(max_workers=3) as pool:
        rs=list(pool.map(one,jobs))
    wins={r['task']:r['body'] for r in rs if r['body']}
    first,_=sc.trial(group,{**prior,**wins},meta)
    if not first['verified']:
        kept={}
        for k,b in sorted(wins.items()):
            if sc.trial(group,{**prior,**kept,k:b},meta)[0]['verified']:
                kept[k]=b
        wins=kept
    final,_=sc.trial(group,{**prior,**wins},meta)
    assert final['verified']
    dump(OUT/'cortenmm-additions.json',wins)
    dump(OUT/'cortenmm-joint.json',dict(old=len(prior),jobs=len(jobs),added=list(wins),replay=final))
    print(group,len(prior)+len(wins),final['summary'],flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('phase',choices=('prepare','ask','verify'))
    parser.add_argument('group',choices=old.GROUPS)
    a=parser.parse_args()
    if a.phase=='verify' and a.group=='cortenmm':
        repository()
    else:
        {'prepare':prepare,'ask':ask,'verify':verify}[a.phase](a.group)
