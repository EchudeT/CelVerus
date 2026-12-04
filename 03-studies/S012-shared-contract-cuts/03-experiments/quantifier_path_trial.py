"""Run the bounded invariant-path search, counting exported proofs under the paired deadline."""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import argparse
import subprocess
import time

import quantifier_paths as graph
import source_portfolio_trial as source

sc, old = source.sc, source.old
read, dump = sc.read, sc.p.rep.dump
OUT = sc.p.STUDY/'04-results/20261120-011/01-outputs'
CAP = {'development':8, 'new':4, 'cortenmm':2}


def prepare(group):
    table = {}
    if group == 'cortenmm':
        with sc.masked_project():
            cat = sc.Catalog(group)
            for m in cat.tasks:
                table[m['id']] = graph.build(cat,cat.target_by_pos[m['file'],m['line'],m['name']])
    else:
        for row in old.rows(group):
            tick=time.monotonic()
            raw = sc.source(row,'development' if group=='development' else 'holdout')
            cat = sc.Catalog.from_extracted(raw,sc.ext.LIBRARY)
            space = graph.build(cat,sc.ext.target_of(cat,row))
            if space:
                space['seconds'] = time.monotonic()-tick
            table[row['task']] = space
    bins=defaultdict(list)
    unique=set()
    for k,space in sorted(table.items()):
        if not space:
            continue
        q=graph.question(space)
        if q and q not in unique:
            unique.add(q)
            project=k.split('__')[0] if group!='cortenmm' else '/'.join(k.split('/')[:3])
            bins[project].append((k,space))
    for pairs in bins.values():
        pairs.sort(key=lambda kv:(-sum(len(c)>1 for o in kv[1]['options'] for c in o['chains']),
                                  -len(kv[1]['options']),sha256(kv[0].encode()).hexdigest()))
    keys=[]
    while any(bins.values()) and len(keys)<CAP[group]:
        for cohort in sorted(bins):
            if bins[cohort] and len(keys)<CAP[group]:
                keys.append(bins[cohort].pop(0)[0])
    dump(OUT/(group+'-spaces.json'),table)
    dump(OUT/(group+'-questions.json'),keys)
    print(group,'spaces',sum(map(bool,table.values())),'questions',len(keys),flush=True)


def answers(group):
    table=read(OUT/(group+'-spaces.json'))
    keys=read(OUT/(group+'-questions.json'))
    def one(k):
        file=OUT/(group+'-answers')/(sha256(k.encode()).hexdigest()[:24]+'.json')
        if file.exists():
            return
        q=graph.question(table[k])
        tick=time.monotonic()
        rec=dict(task=k,question=q,plans=[])
        try:
            r=sc.ext.pivot_search.api.call(sc.ext.MODEL,[dict(role='user',content=q)],2500,'low',85)
            rec['response']={f:r.get(f) for f in ('returned_model','status','text','usage')}
            if r.get('status')=='completed' and r.get('returned_model')==sc.ext.MODEL:
                rec['plans']=graph.decode(table[k],source.prev.u.payload(r['text']))
            rec['status']='valid' if rec['plans'] else 'no_valid_plan'
        except Exception as e:
            rec.update(status='service',reason=type(e).__name__)
        rec['seconds']=time.monotonic()-tick
        dump(file,rec)
    (OUT/(group+'-answers')).mkdir(exist_ok=True)
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(one,keys))


def search(group, model):
    table=read(OUT/(group+'-spaces.json'))
    labels=('model' if model else 'static')
    folder=OUT/(group+'-'+labels)
    folder.mkdir(exist_ok=True)
    all_answers={a['task']:a for a in map(read,(OUT/(group+'-answers')).glob('*.json'))} if model else {}
    def one(row):
        k=row['task']
        dest=folder/(k+'.json')
        if dest.exists():
            return
        s=table[k]
        receipt=all_answers.get(k,{})
        rec=dict(task=k,group=row['group'],accepted=False,checks=[],seconds=0)
        if s:
            raw=sc.source(row,'development' if group=='development' else 'holdout')
            lo,hi=s['region']
            plans=receipt.get('plans',[]) if model else [(0,'')]
            done=read(OUT/(group+'-static')/(k+'.json')) if model else {}
            seen={c['sha256'] for c in done.get('checks',[]) if not c['timeout']}
            tick=time.monotonic()
            previous=done.get('seconds',s['seconds'])+receipt.get('seconds',0)
            for body in graph.packages(s,plans):
                h=sha256(body.encode()).hexdigest()
                left=(1200 if group=='development' else 300)-previous-(time.monotonic()-tick)
                if left<1 or done.get('accepted'):
                    break
                if h in seen:
                    continue
                seen.add(h)
                candidate=(raw[:lo]+body.encode()+raw[hi:]).decode()
                v=sc.ext.verify_one(raw.decode(),candidate,min(left,35))
                rec['checks'].append(dict(sha256=h,accepted=v['accepted'],timeout=v['timeout'],seconds=v['seconds']))
                if v['accepted']:
                    rec.update(accepted=True,body=body)
                    break
            rec['seconds']=previous+time.monotonic()-tick
            if rec['accepted']:
                rec['replay']=sc.ext.verify_one(raw.decode(),candidate,90)
                assert rec['replay']['accepted']
        dump(dest,rec)
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(one,old.rows(group)))


def repository():
    import repository_portfolio_screen as repo
    sc.p.rep.environment()
    incoming,_=repo.menus()
    incoming.update(read(source.OUT/'cortenmm-additions.json'))
    table=read(OUT/'cortenmm-spaces.json')
    responses={a['task']:a for a in map(read,(OUT/'cortenmm-answers').glob('*.json'))}
    meta={m['id']:m for m in sc.inventory('cortenmm')}
    eligible=sorted((k for k,s in table.items() if s and k not in incoming),
                    key=lambda k:(k not in responses,-len(table[k]['options']),sha256(k.encode()).hexdigest()))
    added={}
    checks={}
    for k in eligible[:6]:
        s=table[k]
        plans=[(0,''),*responses.get(k,{}).get('plans',[])]
        bodies=list(dict.fromkeys(graph.packages(s,plans)))
        checks[k]=[]
        with sc.scratch() as temp:
            work=Path(temp)
            sc.copy_source(work)
            start=time.monotonic()
            for body in bodies:
                left=180-(time.monotonic()-start)
                if left<=1:
                    break
                sc.install(work,sc.p.SRC,{k:body},meta)
                try:
                    v=sc.p.verify(work,meta[k]['file'],meta[k]['name'],timeout=min(left,35))
                except subprocess.TimeoutExpired:
                    v=dict(verified=False,summary='timeout')
                checks[k].append(dict(accepted=v['verified'],summary=v['summary']))
                if v['verified'] and sc.trial('cortenmm',{**incoming,**added,k:body},meta)[0]['verified']:
                    added[k]=body
                    break
    replay,_=sc.trial('cortenmm',{**incoming,**added},meta)
    assert replay['verified']
    dump(OUT/'cortenmm-additions.json',added)
    dump(OUT/'cortenmm-joint.json',dict(incoming=len(incoming),eligible=len(eligible),checks=checks,added=list(added),replay=replay))


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('phase',choices=('prepare','ask','static','model','repository'))
    ap.add_argument('group',choices=tuple(CAP))
    args=ap.parse_args()
    if args.phase=='repository':
        repository()
    elif args.phase in ('static','model'):
        search(args.group,args.phase=='model')
    else:
        (prepare if args.phase=='prepare' else answers)(args.group)
