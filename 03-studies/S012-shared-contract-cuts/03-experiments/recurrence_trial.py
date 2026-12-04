"""Charged, source-entry evaluation of guarded induction over a visible recursive specification."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from itertools import zip_longest
from pathlib import Path
import time

import binding_trial as parent
import recurrence_frames as method

t, sc, read, dump = parent.t, parent.sc, parent.read, parent.dump
OUT = sc.p.STUDY/'04-results/20261120-019/01-outputs'


def interleave(streams):
    for group in zip_longest(*streams):
        yield from (body for body in group if body is not None)


def solve(graph, check, obtain, limit, charged, max_checks):
    start = time.monotonic()
    receipts, questions, seen = [], [], set()
    def left():
        return limit - charged - (time.monotonic() - start)
    def result(stage=None, body=None):
        return dict(stage=stage, body=body, checks=receipts, questions=questions,
                    charged=limit-left(), region=graph['space']['region'], eligible=True)
    def search(streams, stage, stop):
        for body in interleave(streams):
            if len(receipts)>=stop or left()<1:
                break
            h=parent.digest(body)
            if h in seen:
                continue
            seen.add(h)
            check_result=check(body,min(22,left()))
            ok=check_result['accepted'] and left()>=0
            receipts.append(dict(hash=h, method=stage, accepted=ok, timeout=check_result['timeout'],
                                 seconds=check_result['seconds']))
            if ok:
                return result(stage,body)
    frames=graph['frames']
    won=search([method.candidates(graph,fr) for fr in frames],'static',min(12,max_checks))
    if won:
        return won
    streams=[];asked=set()
    for frame in frames:
        question=frame['question']
        if not question or question in asked or len(asked)>=2 or left()<5:
            continue
        asked.add(question)
        tick=time.monotonic()
        r=obtain(question,left()) if obtain else None
        if not r:
            continue
        assert r['question']==question
        charged+=max(0,r['seconds']-(time.monotonic()-tick))
        questions.append(dict(hash=parent.digest(question),status=r['status'],seconds=r['seconds']))
        for facts in method.extra_facts(frame,r.get('plans')):
            streams.append(method.candidates(graph,frame,facts))
    won=search(streams,'model',max_checks)
    if won:
        return won
    return search([method.candidates(graph,fr) for fr in frames],'static-tail',max_checks) or result()


def native_file(row,raw,obtain,limit,charged,prepare=method.prepare,solver=solve):
    tick=time.monotonic()
    cat=sc.Catalog.from_extracted(raw,sc.ext.LIBRARY)
    graph=prepare(cat,sc.ext.target_of(cat,row))
    charged+=time.monotonic()-tick
    if not graph:
        return dict(stage=None,eligible=False,checks=[],questions=[],charged=charged)
    def check(body,sec):
        return sc.ext.verify_one(raw.decode(),method.f.source(raw,graph['space'],body),sec)
    rec=solver(graph,check,obtain,limit,charged,30)
    if rec['stage']:
        rec['replay']=check(rec['body'],90)
        assert rec['replay']['accepted']
    return rec


def source_search(row,raw,bank,older,current,limit):
    rec=parent.source_search(row,raw,bank,older,limit)
    if rec['combined'] or rec['charged_seconds']>=limit:
        return rec
    r=native_file(row,raw,lambda q,_:current.get(parent.digest(q)),limit,rec['charged_seconds'])
    rec['charged_seconds']=r['charged']
    if r['stage']:
        rec.update(combined=True,stage='recurrence-'+r['stage'],body=r['body'],region=r['region'],replay=r['replay'])
    return rec


def answers(folder):
    return {p.stem:read(p) for p in folder.glob('*.json')}


def evaluate(group,prior=parent.OUT,out=OUT,native=native_file,extension=None):
    rows=t.old.base.old.rows(group)
    limit=t.old.base.LIMIT[group]
    folder=out/group
    folder.mkdir(parents=True,exist_ok=True)
    confirmed={v['task']:v['ours'] for v in read(prior/(group+'-full-replays.json'))}
    obtain=parent.prompt_service(group,out)
    def raw(row):
        return sc.source(row,'development' if group=='development' else 'holdout')
    def one(row):
        task=row['task']
        dest=folder/(task+'.json')
        if dest.exists():
            return read(dest)
        old=read(prior/group/dest.name)
        won=confirmed.get(task,old['ours'])
        if won or old['charged']>=limit:
            r=dict(stage='prior' if won else None,eligible=False,checks=[],questions=[],charged=old['charged'])
        else:
            r=native(row,raw(row),obtain,limit,old['charged'])
        r.update(task=task,group=row['group'],ours=bool(r['stage']),external=old['external'],service=old['service'])
        dump(dest,r)
        return r
    with ThreadPoolExecutor(max_workers=3) as pool:
        recs=list(pool.map(one,rows))
    bank=read(t.parent.OUT/(group+'-bank.json'))
    older=answers(parent.OUT/(group+'-answers'))
    current=answers(OUT/(group+'-answers'))
    newest=answers(out/(group+'-answers')) if extension else {}
    fresh=[r for r in recs if r['stage'] not in (None,'prior')]
    by_task={r['task']:r for r in rows}
    def cold(r):
        row=by_task[r['task']];src=raw(row)
        def replay(b,a1,a2,a3):
            rec=source_search(row,src,b,a1,a2,limit)
            return extension(row,src,rec,a3,limit) if extension else rec
        traced=replay(bank,older,current,newest)
        empty=replay({},{},{},{})
        return dict(task=r['task'],ours=traced['combined'],stage=traced.get('stage'),native=traced.get('replay'),
                    charged=traced['charged_seconds'],match=traced.get('body')==r['body'],empty_bank=empty['combined'])
    with ThreadPoolExecutor(max_workers=2) as pool:
        replays=list(pool.map(cold,fresh))
    dump(out/(group+'-full-replays.json'),replays)
    print(group,'inherited',sum(r['stage']=='prior' for r in recs),'new confirmed',sum(v['ours'] for v in replays),flush=True)


def repository(out=OUT,prior_additions=None,prepare=method.prepare,solver=solve):
    group='cortenmm';sc.p.rep.environment()
    incoming={**read(t.parent.OUT/'cortenmm-bodies.json'),**read(parent.previous.OUT/'cortenmm-additions.json'),
              **read(parent.OUT/'cortenmm-additions.json')}
    if prior_additions:
        incoming.update(read(prior_additions))
    meta={m['id']:m for m in sc.inventory(group)}
    folder=out/group;folder.mkdir(parents=True,exist_ok=True)
    jobs={};scanned=[]
    with sc.masked_project():
        cat=sc.Catalog(group)
        for m in cat.tasks:
            k=m['id']
            if k in incoming:
                continue
            scanned.append(k)
            tick=time.monotonic()
            g=prepare(cat,cat.target_by_pos[m['file'],m['line'],m['name']],True)
            if g:
                jobs[k]=(g,time.monotonic()-tick)
    dump(out/'cortenmm-screen.json',dict(scanned=scanned,eligible=list(jobs)))
    obtain=parent.prompt_service(group,out)
    def one(k):
        dest=folder/(parent.digest(k)[:22]+'.json')
        if dest.exists():
            return read(dest)
        m=meta[k];raw=(sc.p.SRC/m['file']).read_bytes();graph,setup=jobs[k]
        with sc.scratch() as td:
            work=Path(td);sc.copy_source(work)
            def check(b,sec):
                return parent.previous.check_module(work,m,raw,graph['space'],None,b,sec)
            r=solver(graph,check,obtain,160,setup,16)
        r['task']=k;dump(dest,r)
        return r
    with ThreadPoolExecutor(max_workers=2) as pool:
        recs=list(pool.map(one,jobs))
    added={}
    for r in recs:
        if r['stage'] and sc.trial(group,{**incoming,**added,r['task']:r['body']},meta)[0]['verified']:
            added[r['task']]=r['body']
    final,_=sc.trial(group,{**incoming,**added},meta)
    assert final['verified']
    dump(out/'cortenmm-joint.json',dict(incoming=len(incoming),scanned=len(scanned),tested=len(jobs),added=list(added),replay=final))
    dump(out/'cortenmm-additions.json',added)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('group',choices=('development','new','cortenmm','all'))
    args=parser.parse_args()
    if args.group=='all':
        for group in ('development','new'):
            evaluate(group)
        repository()
    elif args.group=='cortenmm':
        repository()
    else:
        evaluate(args.group)
