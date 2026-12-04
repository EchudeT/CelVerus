"""Complete-function evaluation of joined witness certificates and a sealed two-project transfer pilot."""
from concurrent.futures import ThreadPoolExecutor
from collections import Counter
from pathlib import Path
import argparse
import time

import relational_witness as method
import transition_trial as prior
from witness_split import OUT,RUN

r=prior.before
t=r.t
sc=r.sc
digest=r.parent.digest
read,dump=r.read,r.dump


def native(row,raw,limit,charged,obtain):
    start=time.monotonic()
    checks=[];asked={};plan={};seen=set()
    def left():
        return limit-charged-(time.monotonic()-start)
    def record(stage=None,body=None):
        return dict(stage=stage,body=body,charged=limit-left(),checks=checks,
                    questions=[dict(hash=h,status=v['status'],seconds=v['seconds']) for h,v in asked.items()],
                    eligible=bool(graph),region=graph['space']['region'] if graph else None)
    cat=sc.Catalog.from_extracted(raw,sc.ext.LIBRARY)
    graph=method.prepare(cat,sc.ext.target_of(cat,row))
    if not graph:return record()
    for i,l in enumerate(graph['leaves']):
        q=l['q']
        if not q or not obtain or left()<5:continue
        h=digest(q)
        if h not in asked:
            if len(asked)>=2:continue
            tick=time.monotonic();v=obtain(q,left())
            if not v:continue
            assert v['question']==q
            charged+=max(0,v['seconds']-(time.monotonic()-tick))
            asked[h]=v
        v=asked[h].get('plans')
        ids=v.get('pick') if isinstance(v,dict) else None
        if isinstance(ids,list):
            ids=list(dict.fromkeys(k for k in ids if type(k) is int and 0<=k<len(l['groups'])))[:2]
            if ids:plan[i]=ids
    for label,plans,stop in [('model',plan,6),('enumerated',{},18)]:
        if label=='model' and not plans:continue
        if left()<1:break
        for body in method.candidates(graph,plans):
            if len(checks)>=stop or left()<1:break
            h=digest(body)
            if h in seen:continue
            seen.add(h)
            source=method.f.source(raw,graph['space'],body)
            v=sc.ext.verify_one(raw.decode(),source,min(22,left()))
            won=v['accepted'] and left()>=0
            checks.append(dict(hash=h,stage=label,accepted=won,seconds=v['seconds'],timeout=v['timeout']))
            if won:
                rec=record(label,body);rec['replay']=sc.ext.verify_one(raw.decode(),source,90)
                assert rec['replay']['accepted']
                return rec
    return record()


def source_search(row,raw,banks,answers,limit):
    p18,p19,p20,p21=answers
    old=r.source_search(row,raw,banks,p18,p19,limit)
    old=prior.extension(row,raw,old,p20,limit)
    if old['combined'] or old['charged_seconds']>=limit:return old
    v=native(row,raw,limit,old['charged_seconds'],lambda q,_:p21.get(digest(q)))
    old['charged_seconds']=v['charged']
    if v['stage']:
        old.update(combined=True,stage='witness-'+v['stage'],body=v['body'],region=v['region'],replay=v['replay'])
    return old


def append(group):
    folder=OUT/group;folder.mkdir(parents=True,exist_ok=True)
    rows=t.old.base.old.rows(group);limit=t.old.base.LIMIT[group]
    wins={v['task']:v['ours'] for v in read(prior.OUT/(group+'-full-replays.json'))}
    obtain=r.parent.prompt_service(group,OUT)
    def raw(row):return sc.source(row,'development' if group=='development' else 'holdout')
    def one(row):
        path=folder/(row['task']+'.json')
        if path.exists():return read(path)
        old=read(prior.OUT/group/path.name);won=wins.get(row['task'],old['ours'])
        if won or old['charged']>=limit:
            v=dict(stage='prior' if won else None,eligible=False,charged=old['charged'],questions=[],checks=[])
        else:v=native(row,raw(row),limit,old['charged'],obtain)
        v.update(task=row['task'],group=row['group'],ours=bool(v['stage']),external=old['external'],service=old['service'])
        dump(path,v);return v
    with ThreadPoolExecutor(max_workers=3) as pool:
        records=list(pool.map(one,rows))
    bank=read(t.parent.OUT/(group+'-bank.json'))
    answers=[r.answers(out/(group+'-answers')) for out in (r.parent.OUT,r.OUT,prior.OUT,OUT)]
    by_task={row['task']:row for row in rows}
    def replay(v):
        row=by_task[v['task']];src=raw(row)
        w=source_search(row,src,bank,answers,limit)
        empty=source_search(row,src,{},[{}]*4,limit)
        return dict(task=v['task'],ours=w['combined'],stage=w.get('stage'),charged=w['charged_seconds'],
                    native=w.get('replay'),match=w.get('body')==v['body'],empty_bank=empty['combined'])
    with ThreadPoolExecutor(max_workers=3) as pool:
        audited=list(pool.map(replay,[v for v in records if v['stage'] not in (None,'prior')]))
    dump(OUT/(group+'-full-replays.json'),audited)
    print(group,'new',sum(v['ours'] for v in audited),flush=True)


def transfer(row,obtain,limit=300,raw=None):
    if raw is None:
        raw=sc.source(row,'holdout')
    first=native(row,raw,limit,0,obtain)
    result=dict(task=row['task'],group=row['group'],source_sha256=digest(raw.decode()),witness=first,
                stage=first['stage'],accepted=bool(first['stage']),seconds=first['charged'],factor_questions=[])
    if result['accepted']:
        result.update(body=first['body'],region=first['region'],replay=first['replay'])
        return result
    start=time.monotonic();extra=0
    def remaining():return limit-first['charged']-extra-(time.monotonic()-start)
    cat=sc.Catalog.from_extracted(raw,sc.ext.LIBRARY);space=t.old.shape.build(cat,sc.ext.target_of(cat,row))
    factors={};seen=set()
    for fac in (space or {}).get('factors',[]):
        full=t.old.shape.question(space,fac)
        if not full or len(seen)>=2 or remaining()<5:continue
        # Preserve complete lines and the IDs the model actually saw.
        lines=[]
        for ln in full.splitlines():
            if sum(len(x)+1 for x in lines)+len(ln)<=1650:lines.append(ln)
        q='\n'.join(lines)
        if not any(ln.startswith('Goal ') for ln in lines):continue
        if digest(q) in seen:continue
        seen.add(digest(q));tick=time.monotonic();reply=obtain(q,remaining()) if obtain else None
        if reply is None:continue
        extra+=max(0,reply['seconds']-(time.monotonic()-tick))
        plans=t.old.shape.decode(space,fac,q,reply.get('plans'))
        result['factor_questions'].append(dict(hash=digest(q),status=reply['status'],seconds=reply['seconds']))
        # API and setup are already debited here; downstream replay will debit native work.
        factors[digest(full)]=dict(question=full,plans=plans,seconds=0)
    rest=remaining()
    if rest<1:
        result['seconds']=limit-rest
        return result
    old=r.source_search(row,raw,{'factors':factors},{},{},rest)
    old=prior.extension(row,raw,old,{},rest)
    result['seconds']=limit-rest+old['charged_seconds']
    if old['combined'] and result['seconds']<=limit:
        result.update(accepted=True,stage=old['stage'],body=old['body'],region=old['region'],replay=old['replay'])
    return result


def projects():
    folder=OUT/'projects';folder.mkdir(parents=True,exist_ok=True)
    rows=read(RUN/'project-split.json')['rows']
    live=r.parent.prompt_service('projects',OUT)
    def one(row):
        p=folder/(row['task']+'.json')
        if not p.exists():dump(p,transfer(row,live))
        return read(p)
    with ThreadPoolExecutor(max_workers=2) as pool:records=list(pool.map(one,rows))
    answers=r.answers(OUT/'projects-answers')
    audited=[]
    for row,v in zip(rows,records):
        if not v['accepted']:continue
        replay=transfer(row,lambda q,_:answers.get(digest(q)))
        audited.append(dict(task=row['task'],accepted=replay['accepted'],seconds=replay['seconds'],
                            same_body=replay.get('body')==v.get('body'),native=replay.get('replay')))
    dump(OUT/'projects-replays.json',audited)
    print('projects',sum(v['accepted'] for v in audited),'of',len(rows),flush=True)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('group',choices=('all','development','new','projects'))
    g=ap.parse_args().group
    if g in ('all','projects'):projects()
    for cohort in ('development','new'):
        if g in ('all',cohort):append(cohort)
