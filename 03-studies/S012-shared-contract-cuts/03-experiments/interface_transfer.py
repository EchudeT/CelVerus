"""Preset, answer-blind deployment on Verus-Bench and joint patch verification on MathSpec."""
from collections import Counter,defaultdict
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import islice,zip_longest
from pathlib import Path
import argparse
import json
import time

import interface_trial_run as frozen
import observer_external

sc,read,dump=frozen.sc,frozen.read,frozen.dump
RUN=sc.p.STUDY/'04-results/20261120-023'
OUT=RUN/'01-outputs'
SALT='S012/interface-certificate-transfer/v1'


def threshold():
    v=read(frozen.OUT/'paired.json')
    assert v['n']==95 and v['ours']>v['baseline']==88


def register():
    historical=[r for r in read(sc.ext.RUN/'cohort.json') if r['benchmark']=='Verus-Bench']
    used={r['task'] for r in historical}
    source=sc.ext.ROOT/'90-resources/benchmarks/verus-bench/upstream/tasks.jsonl'
    groups=defaultdict(list)
    for line in source.read_text(encoding='utf8').splitlines():
        obj=json.loads(line)
        if obj['task_id'] not in used:
            groups[obj['source']].append((obj['task_id'],obj['task']))
    folder=RUN/'inputs';folder.mkdir(exist_ok=True)
    rows=[]
    for g in sorted(groups):
        ordered=sorted(groups[g],key=lambda x:sha256((SALT+'/'+x[0]).encode()).digest())
        for k,src in ordered[:5]:
            path=folder/(k+'.rs');raw=src.encode();path.write_bytes(raw)
            rows.append(dict(task=k,benchmark='Verus-Bench',group=g,input=path.relative_to(sc.ext.ROOT).as_posix(),
                             sha256=sha256(raw).hexdigest()))
    assert len(used)==11 and len(rows)==16 and len({r['task'] for r in rows}|used)==27
    dump(RUN/'split.json',dict(salt=SALT,population_sha256=sha256(source.read_bytes()).hexdigest(),
         fresh_population={k:len(v) for k,v in groups.items()},historical=historical,fresh=rows))


def official_archived(row):
    directory=Path(row['input']).parent
    old=read(directory/'result.json')
    assert old['model']=='glm-5.3-flash' and old['effort']=='low' and old['config']['seconds']==1200
    hit=old['accepted'] and old['seconds']<=1200
    replay=None
    if hit:
        body=(directory/old['final_candidate']).read_text(encoding='utf8')
        replay=sc.ext.verify_one(sc.ext.source(row).decode(),body,90)
        hit=replay['accepted']
    return dict(task=row['task'],accepted=hit,replay=replay,seconds=old['seconds'],service=old['infrastructure_error'])


def deployment(row,raw,obtain,limit):
    first=frozen.native(row,raw,limit,0,obtain)
    result=dict(task=row['task'],group=row['group'],source_sha256=sha256(raw).hexdigest(),stage=first['stage'],
                eligible=first['eligible'],seconds=first['charged'],accepted=bool(first['stage']),interface=first)
    if result['accepted']:
        result.update(body=first['body'],region=first['region'],replay=first['replay'])
    elif limit-first['charged']>=1:
        v=frozen.prior.transfer(row,obtain,limit-first['charged'],raw)
        result.update(seconds=first['charged']+v['seconds'],accepted=v['accepted'] and first['charged']+v['seconds']<=limit,
                      stage=v['stage'],witness_questions=v['witness']['questions'],factor_questions=v['factor_questions'])
        if result['accepted']:
            result.update(body=v['body'],region=v['region'],replay=v['replay'])
    return result


def extracted(group):
    threshold()
    rows=read(RUN/'split.json')[group]
    obtain=frozen.prior.r.parent.prompt_service(group,OUT)
    folder=OUT/group;folder.mkdir(parents=True,exist_ok=True)
    limit=1200 if group=='historical' else 300
    def source(row):return sc.ext.source(row) if group=='historical' else sc.source(row,'holdout')
    def one(row):
        p=folder/(row['task']+'.json')
        if not p.exists():dump(p,deployment(row,source(row),obtain,limit))
        return read(p)
    with ThreadPoolExecutor(max_workers=2) as pool:records=list(pool.map(one,rows))
    answers=frozen.prior.r.answers(OUT/(group+'-answers'))
    replays={}
    for row,v in zip(rows,records):
        if v['accepted']:
            z=deployment(row,source(row),lambda q,_:answers.get(frozen.digest(q)),limit)
            replays[row['task']]=dict(accepted=z['accepted'],same_body=z.get('body')==v.get('body'),seconds=z['seconds'],native=z.get('replay'))
    dump(OUT/(group+'-replays.json'),replays)
    if group=='historical':
        dest=OUT/'historical-official';dest.mkdir(exist_ok=True)
        for row in rows:
            dump(dest/(row['task']+'.json'),official_archived(row))
    print(group,len(rows),'cold positives',sum(v['accepted'] for v in replays.values()),flush=True)


def score(g):
    shots=read(RUN/'split.json')[g];replays=read(OUT/(g+'-replays.json'))
    records=[];limit=1200 if g=='historical' else 300
    for row in shots:
        k=row['task'];p=k+'.json'
        src=sc.ext.source(row) if g=='historical' else sc.source(row,'holdout')
        rec=read(OUT/g/p);other=read(OUT/(g+'-official')/p)
        assert rec['source_sha256']==sha256(src).hexdigest()
        v=replays.get(k,{})
        ours=bool(v.get('accepted') and v.get('native',{}).get('accepted') and v['seconds']<=limit and rec['seconds']<=limit)
        official=bool(other['accepted'] and other['replay']['accepted'] and other['seconds']<=limit)
        records.append(dict(task=k,group=row['group'],ours=ours,official=official,interface_eligible=rec['eligible'],
                            stage=rec['stage'],service=bool(other['service'])))
    return dict(n=len(shots),ours=sum(v['ours'] for v in records),official=sum(v['official'] for v in records),
                both=sum(v['ours'] and v['official'] for v in records),service=sum(v['service'] for v in records),rows=records)


def mathspec():
    threshold();sc.p.rep.environment()
    original=read(sc.p.STUDY/'04-results/20261119-011/01-outputs/joint.json')
    active={k:v['body'] for k,v in original['selected'].items()};assert len(active)==84
    metas=sc.inventory('mathspec');meta={v['id']:v for v in metas}
    assert len(meta)==104
    packages={};scanned=[]
    with sc.masked_project('mathspec'):
        cat=sc.Catalog('mathspec',tasks=metas)
        for k,m in meta.items():
            if k in active:continue
            scanned.append(k)
            d=cat.target_by_pos.get((m['file'],m['line'],m['name']))
            if not d:continue
            g=frozen.streams(cat,d,None)
            if g and g[1]:packages[k]=g[1]
    initial,_=sc.trial('mathspec',active,meta)
    assert initial['verified']
    dump(OUT/'mathspec-screen.json',dict(scanned=scanned,eligible=list(packages)))
    checks=[];added={}
    for k,families in packages.items():
        tick=time.monotonic();seen=set()
        bodies=(b for row in zip_longest(*families.values()) for b in row if b)
        for body in bodies:
            if body in seen:continue
            if len(seen)>=12 or time.monotonic()-tick>=160:break
            seen.add(body)
            v,_=sc.trial('mathspec',{**active,**added,k:body},meta)
            passed=v['verified'] and time.monotonic()-tick<=160
            checks.append(dict(task=k,accepted=passed,seconds=v['seconds'],hash=frozen.digest(body)))
            if passed:added[k]=body;break
    final,_=sc.trial('mathspec',{**active,**added},meta);assert final['verified']
    dump(OUT/'mathspec.json',dict(total=len(meta),inherited=len(active),added=added,checks=checks,
                                 simultaneous=len(active)+len(added),initial=initial,final=final))
    print('MathSpec joint',len(active)+len(added),flush=True)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('action',choices=('register','official','historical','fresh','mathspec','score'))
    a=ap.parse_args().action
    if a=='register':register()
    if a=='official':
        threshold()
        observer_external.main(read(RUN/'split.json')['fresh'],OUT/'fresh-official')
    if a in ('historical','fresh'):extracted(a)
    if a=='mathspec':mathspec()
    if a=='score':
        dump(OUT/'verus-bench-paired.json',{g:score(g) for g in ('historical','fresh')})
