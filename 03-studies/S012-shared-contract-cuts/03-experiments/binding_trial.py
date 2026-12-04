"""Run the scoped binding search as a charged continuation of the frozen premise pipeline."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import argparse
import json
from pathlib import Path
from threading import Lock, Semaphore
import time

import binding_closure as method

previous, t = method.previous, method.t
sc, read, dump = t.sc, t.read, t.dump
OUT=sc.p.STUDY/'04-results/20261120-018/01-outputs'
MODEL='glm-5.3-flash'
api_slots=Semaphore(2)
guard=Lock()
per_prompt={}


def digest(text):
    return sha256(text.encode()).hexdigest()


def prompt_service(group, out=OUT):
    folder=out/(group+'-answers')
    folder.mkdir(parents=True,exist_ok=True)
    def obtain(q,remaining):
        h=digest(q);path=folder/(h+'.json')
        with guard:
            lock=per_prompt.setdefault((folder,h),Lock())
        with lock:
            if path.exists():
                r=read(path)
                assert r['question']==q
                return r
            with api_slots:
                start=time.monotonic()
                r=dict(question=q,plans={},status='service')
                try:
                    a=sc.ext.pivot_search.api.call(MODEL,[dict(role='user',content=q)],650,'low',min(65,remaining))
                    r['response']={k:a.get(k) for k in ('text','status','returned_model','usage')}
                    if a.get('status')=='completed' and a.get('returned_model')==MODEL:
                        r.update(status='completed',plans=method.joins.payload(a['text']))
                except Exception as e:
                    r['reason']=type(e).__name__
                r['seconds']=time.monotonic()-start
                dump(path,r)
                return r
    return obtain


def solve(graph,check,limit,charged,obtain):
    start=time.monotonic()
    receipts=[];seen=set();questions=[];prior_delays=0
    def left():
        return limit-charged-prior_delays-(time.monotonic()-start)
    selections=[[] for _ in graph['leaves']]
    def try_body(body,label,fac=None):
        h=digest((method.f.wrap(fac) if fac else '')+'\0'+body)
        if h in seen or len(body)>182000 or left()<1 or len(receipts)>=24:
            return False
        seen.add(h)
        v=check(fac,body,min(25,left()))
        ok=v['accepted'] and left()>=0
        receipts.append(dict(method=label,accepted=ok,timeout=v['timeout'],seconds=v['seconds'],hash=h))
        return ok
    def result(stage,body=None):
        return dict(stage=stage,body=body,checks=receipts,questions=questions,charged=limit-left(),
                    region=graph['space']['region'])
    for stage in ('static','model'):
        if stage=='model':
            eligible=sorted(((i,x['question']) for i,x in enumerate(graph['leaves']) if x['question']),
                            key=lambda z:(-len(graph['leaves'][z[0]]['options']),z[0]))
            used={}
            for i,q in eligible:
                if q not in used and (len(used)>=2 or left()<5):
                    continue
                if q not in used:
                    tick=time.monotonic()
                    r=obtain(q,left()) if obtain else None
                    if r is None:
                        continue
                    # Charge cached model latency too. Discard infrastructure queueing only on replay;
                    # live elapsed time already includes local queueing and the provider call.
                    prior_delays+=max(0,r['seconds']-(time.monotonic()-tick))
                    assert r['question']==q
                    used[q]=r
                    questions.append(dict(hash=digest(q),status=r['status'],seconds=r['seconds']))
                selections[i]=method.decode(graph['leaves'][i],used[q].get('plans'))
            if not any(selections):
                break
        for body in method.packages(graph,selections,stage=='model'):
            if try_body(body,stage+'/joint'):
                return result(stage,body)
        if left()<1:
            break
    # When one large bundle spoils the other local results, certify components independently.
    space=graph['space'];parts=[]
    for i,leaf in enumerate(graph['leaves']):
        if left()<1 or len(receipts)>=23:
            break
        for val in dict.fromkeys([*selections[i],'']):
            fragment=method.code(leaf,val,48)
            body=method.f.restore(space,'\n'.join([*parts,fragment]))
            if try_body(body,'factor',leaf['fac']):
                parts.append(fragment)
                break
    if parts:
        body=method.f.restore(space,'\n'.join([*parts,*graph['bridges']]))
        if try_body(body,'composed'):
            return result('composed',body)
    return result(None)


def native_file(row,raw,obtain,limit,charged):
    start=time.monotonic()
    cat=sc.Catalog.from_extracted(raw,sc.ext.LIBRARY)
    graph=method.prepare(cat,sc.ext.target_of(cat,row))
    charged+=time.monotonic()-start
    if not graph:
        return dict(stage=None,eligible=False,checks=[],questions=[],charged=charged)
    space=graph['space'];original=raw.decode()
    def check(fac,body,sec):
        context=method.f.source(raw,space,space['base'],fac) if fac else original
        return sc.ext.verify_one(context,method.f.source(raw,space,body,fac),sec)
    r=solve(graph,check,limit,charged,obtain)
    r['eligible']=True
    if r['stage']:
        r['replay']=check(None,r['body'],90)
        assert r['replay']['accepted']
    return r


def source_search(row,raw,banks,answers,limit):
    old=t.source_search(row,raw,banks,limit,previous.routes)
    if old['combined'] or old['charged_seconds']>=limit:
        return old
    r=native_file(row,raw,lambda q,left:answers.get(digest(q)),limit,old['charged_seconds'])
    old['charged_seconds']=r['charged']
    if r['stage']:
        old.update(combined=True,stage='binding-'+r['stage'],body=r['body'],region=r['region'],replay=r['replay'])
    return old


def evaluate(g):
    rows=t.old.base.old.rows(g)
    folder=OUT/g;folder.mkdir(exist_ok=True,parents=True)
    last={v['task']:v['ours'] for v in read(previous.OUT/(g+'-full-replays.json'))}
    obtain=prompt_service(g)
    limit=t.old.base.LIMIT[g]
    def one(row):
        k=row['task'];dest=folder/(k+'.json')
        if dest.exists():
            return read(dest)
        old=read(previous.OUT/g/(k+'.json'))
        won=last.get(k,old['ours'])
        if won or old['charged']>=limit:
            r=dict(stage='prior' if won else None,eligible=False,checks=[],questions=[],charged=old['charged'])
        else:
            r=native_file(row,sc.source(row,'development' if g=='development' else 'holdout'),obtain,limit,old['charged'])
        r.update(task=k,ours=bool(r['stage']),group=row['group'],external=old['external'],service=old['service'])
        dump(dest,r)
        return r
    with ThreadPoolExecutor(max_workers=3) as pool:
        records=list(pool.map(one,rows))
    print(g,'checks complete',sum(r['ours'] for r in records),flush=True)
    banks=read(t.parent.OUT/(g+'-bank.json'))
    answers={p.stem:read(p) for p in (OUT/(g+'-answers')).glob('*.json')}
    def cold(r):
        if r['stage'] in ('prior',None):
            return None
        row=next(row for row in rows if row['task']==r['task']);raw=sc.source(row,'development' if g=='development' else 'holdout')
        v=source_search(row,raw,banks,answers,limit)
        control=source_search(row,raw,{}, {},limit)
        return dict(task=r['task'],ours=v['combined'],stage=v.get('stage'),native=v.get('replay'),charged=v['charged_seconds'],
                    match=v.get('body')==r['body'],empty_bank=control['combined'])
    with ThreadPoolExecutor(max_workers=2) as pool:
        result=[r for r in pool.map(cold,records) if r]
    dump(OUT/(g+'-full-replays.json'),result)


def repository():
    g='cortenmm'; sc.p.rep.environment()
    incoming={**read(t.parent.OUT/'cortenmm-bodies.json'),**read(previous.OUT/'cortenmm-additions.json')}
    meta={m['id']:m for m in sc.inventory(g)}
    jobs={};scanned=[];prep={}
    with sc.masked_project():
        cat=sc.Catalog(g)
        for m in cat.tasks:
            k=m['id']
            if k in incoming:
                continue
            target=cat.target_by_pos[m['file'],m['line'],m['name']]
            tick=time.monotonic()
            if not method.sr.positive_scopes(cat,target,'requires',max_depth=9,max_nodes=1500,max_scopes=80):
                scanned.append(k);continue
            graph=method.prepare(cat,target,True)
            if graph:
                jobs[k]=graph;prep[k]=time.monotonic()-tick
            scanned.append(k)
    dump(OUT/'cortenmm-screen.json',dict(scanned=scanned,eligible=list(jobs)))
    folder=OUT/g;folder.mkdir(exist_ok=True)
    obtain=prompt_service(g)
    def one(k):
        dest=folder/(digest(k)[:22]+'.json')
        if dest.exists():
            return read(dest)
        m=meta[k];raw=(sc.p.SRC/m['file']).read_bytes(); graph=jobs[k]
        with sc.scratch() as td:
            work=Path(td);sc.copy_source(work)
            def check(fac,b,sec):
                return previous.check_module(work,m,raw,graph['space'],fac,b,sec)
            r=solve(graph,check,160,prep[k],obtain)
        r['task']=k;dump(dest,r)
        return r
    with ThreadPoolExecutor(max_workers=2) as pool:
        results=list(pool.map(one,jobs))
    added={}
    for r in results:
        if r['stage'] and sc.trial(g,{**incoming,**added,r['task']:r['body']},meta)[0]['verified']:
            added[r['task']]=r['body']
    final,_=sc.trial(g,{**incoming,**added},meta)
    assert final['verified']
    dump(OUT/'cortenmm-additions.json',added)
    dump(OUT/'cortenmm-joint.json',dict(incoming=len(incoming),scanned=len(scanned),tested=len(jobs),added=list(added),replay=final))


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('group',choices=('development','new','cortenmm','file','all'))
    ap.add_argument('--source',type=Path);ap.add_argument('--target');ap.add_argument('--bank',type=Path)
    ap.add_argument('--answers',type=Path);ap.add_argument('--seconds',type=int,default=1200)
    a=ap.parse_args()
    if a.group=='file':
        answers={p.stem:read(p) for p in a.answers.glob('*.json')} if a.answers else {}
        print(json.dumps(source_search(dict(task=a.target,group='file',benchmark='VeruSAGE-Bench'),
            a.source.read_bytes(),read(a.bank) if a.bank else {},answers,a.seconds),ensure_ascii=False))
    elif a.group=='all':
        for group in ('development','new'):
            evaluate(group)
        repository()
    elif a.group=='cortenmm':
        repository()
    else:
        evaluate(a.group)
