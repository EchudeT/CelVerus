"""Run witness and executable-site subspaces on the fixed files previously scored by AutoVerus."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import argparse
import subprocess
import time

import constructive_space as cs
import substitution_trial as prev

old,sc=prev.old,prev.sc
read,dump=prev.read,prev.dump
RUN=sc.p.STUDY/'04-results/20261120-009'
OUT=RUN/'01-outputs'


def prepare(group):
    table={}
    if group=='cortenmm':
        with sc.masked_project():
            cat=sc.Catalog(group)
            for m in cat.tasks:
                t=cat.target_by_pos[m['file'],m['line'],m['name']]
                table[m['id']]=cs.build(cat,t) if t.mode=='proof' else None
    else:
        for r in old.rows(group):
            tick=time.monotonic()
            raw=sc.source(r,'development' if group=='development' else 'holdout')
            cat=sc.Catalog.from_extracted(raw,sc.ext.LIBRARY)
            s=cs.build(cat,sc.ext.target_of(cat,r))
            if s:
                s['prepare_seconds']=time.monotonic()-tick
            table[r['task']]=s
    questions={}
    for k,s in table.items():
        if s:
            s['question']=cs.question(s)
            if s['question']:
                questions.setdefault(s['question'],[]).append(k)
    dump(OUT/(group+'-spaces.json'),table)
    dump(OUT/(group+'-questions.json'),list(questions.values()))
    print(group,'applicable',sum(map(bool,table.values())),'cards',len(questions),flush=True)


def answer(group,k):
    return OUT/(group+'-answers')/(sha256(k.encode()).hexdigest()[:24]+'.json')


def ask(group):
    table=read(OUT/(group+'-spaces.json'))
    question_sets=read(OUT/(group+'-questions.json'))
    (OUT/(group+'-answers')).mkdir(exist_ok=True)
    def query(keys):
        k=keys[0]
        if answer(group,k).exists():
            rec=read(answer(group,k))
        else:
            s=table[k]
            tick=time.monotonic()
            rec=dict(prompt_for=k,plans=[])
            try:
                r=sc.ext.pivot_search.api.call(sc.ext.MODEL,[dict(role='user',content=s['question'])],3200,'low',100)
                rec['response']={f:r.get(f) for f in ('returned_model','status','text','usage','incomplete_details')}
                if r['status']=='completed' and r['returned_model']==sc.ext.MODEL:
                    rec['plans']=cs.decode(s,prev.u.payload(r['text']))
                rec['status']='valid' if rec['plans'] else 'no_valid_plan'
            except Exception as e:
                rec.update(status='service',reason=type(e).__name__)
            rec['seconds']=time.monotonic()-tick
        for key in keys:
            dump(answer(group,key),rec)
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(query,question_sets))


def verify(group,model):
    stage='combined' if model else 'static'
    table=read(OUT/(group+'-spaces.json'))
    folder=OUT/(group+'-'+stage)
    folder.mkdir(exist_ok=True)
    def one(row):
        k=row['task']
        dest=folder/(k+'.json')
        if dest.exists():
            return read(dest)
        s=table[k]
        earlier=read(prev.OUT/group/(k+'.json'))
        elapsed=earlier['seconds']+(s or {}).get('prepare_seconds',0)
        limit=1200 if group=='development' else 300
        result=dict(task=k,group=row['group'],previous=earlier['accepted'],stage=None,checks=[])
        if s and not earlier['accepted']:
            raw=sc.source(row,'development' if group=='development' else 'holdout')
            original=raw.decode()
            lo,hi=s['region']
            if model:
                static=read(OUT/(group+'-static')/(k+'.json'))
                reply=read(answer(group,k)) if answer(group,k).exists() else dict(plans=[],seconds=0)
                elapsed=static['seconds']+reply['seconds']
                if static['stage'] and elapsed<=limit:
                    result.update(stage='static',body=static['body'])
                plans=reply['plans']
                seen={v['sha256'] for v in static['checks'] if not v['timeout']}
            else:
                plans=cs.static(s)
                seen=set()
            if not result['stage']:
                start=time.monotonic()
                for body in cs.packages(s,plans):
                    digest=sha256(body.encode()).hexdigest()
                    left=limit-elapsed-(time.monotonic()-start)
                    if left<1:
                        break
                    if digest in seen:
                        continue
                    seen.add(digest)
                    candidate=(raw[:lo]+body.encode()+raw[hi:]).decode()
                    native=sc.ext.verify_one(original,candidate,min(left,35))
                    result['checks'].append(dict(sha256=digest,**native))
                    if native['accepted'] and elapsed+time.monotonic()-start<=limit:
                        result.update(stage='model' if model else 'static',body=body)
                        break
                elapsed+=time.monotonic()-start
            if result['stage']:
                body=result['body']
                result['region']=[lo,hi]
                result['replay']=sc.ext.verify_one(original,(raw[:lo]+body.encode()+raw[hi:]).decode(),90)
                assert result['replay']['accepted']
        result.update(accepted=bool(result['previous'] or result['stage']),seconds=elapsed)
        dump(dest,result)
        return result
    with ThreadPoolExecutor(max_workers=3) as pool:
        rs=list(pool.map(one,old.rows(group)))
    print(group,stage,len(rs),sum(r['accepted'] for r in rs),flush=True)


def repository():
    from pathlib import Path
    sc.p.rep.environment()
    table=read(OUT/'cortenmm-spaces.json')
    earlier={**read(old.prior.REV_BASE),**read(old.prior.OUT/'cortenmm-additions.json'),
             **read(old.OUT/'cortenmm-additions.json'),**read(prev.OUT/'cortenmm-additions.json')}
    meta={m['id']:m for m in sc.inventory('cortenmm')}
    jobs=[k for k,s in table.items() if s and k not in earlier]
    kept={}
    notes={}
    for k in jobs:
        s=table[k]
        reply=read(answer('cortenmm',k)) if answer('cortenmm',k).exists() else dict(plans=[])
        candidates=cs.packages(s,[*cs.static(s),*reply['plans']])
        notes[k]=[]
        with sc.scratch() as tmp:
            work=Path(tmp)
            sc.copy_source(work)
            for b in candidates:
                sc.install(work,sc.p.SRC,{k:b},meta)
                try:
                    v=sc.p.verify(work,meta[k]['file'],meta[k]['name'],timeout=45)
                except subprocess.TimeoutExpired:
                    v=dict(verified=False,summary='timeout')
                notes[k].append(dict(verified=v['verified'],summary=v['summary']))
                if v['verified'] and sc.trial('cortenmm',{**earlier,**kept,k:b},meta)[0]['verified']:
                    kept[k]=b
                    break
    replay,_=sc.trial('cortenmm',{**earlier,**kept},meta)
    assert replay['verified']
    dump(OUT/'cortenmm-additions.json',kept)
    dump(OUT/'cortenmm-joint.json',dict(old=len(earlier),eligible=jobs,accepted=list(kept),checks=notes,replay=replay))


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('phase',choices=('prepare','ask','static','combined'))
    parser.add_argument('group',choices=old.GROUPS)
    a=parser.parse_args()
    if a.phase in ('prepare','ask'):
        (prepare if a.phase=='prepare' else ask)(a.group)
    elif a.group=='cortenmm':
        repository()
    else:
        verify(a.group,a.phase=='combined')
