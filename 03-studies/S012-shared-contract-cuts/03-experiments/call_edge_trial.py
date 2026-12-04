"""Evaluate contract-edge proof search on a masked native crate and a sealed extracted panel."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import subprocess
import time

import call_edge_panel as panel
import call_edge_search as search
import interface_crate_trial as crate

sc, base, OUT = crate.sc, crate.base, panel.OUT
read, dump = base.read, base.dump


def solve(graph, setup, limit, check, obtain=None, cap=8, programs=search.programs):
    start=time.monotonic()
    def left():
        return limit-setup-(time.monotonic()-start)
    record=dict(eligible=bool(graph),accepted=False,checks=[],question=None)
    if not graph:
        return dict(record,seconds=limit-left())
    record['groups']=len(graph['groups'])
    selected=[]
    q=graph['question']
    if obtain and q and left()>5:
        tick=time.monotonic()
        reply=obtain(q,left())
        if reply:
            assert reply['question']==q
            setup+=max(0,reply['seconds']-(time.monotonic()-tick))
            ids=reply['plans'].get('pick',[]) if isinstance(reply.get('plans'),dict) else []
            shown=len(q.splitlines())-2
            if isinstance(ids,list):
                selected=list(dict.fromkeys(i for i in ids[:2] if type(i) is int and 0<=i<shown))
            record['question']=dict(digest=base.digest(q),status=reply['status'],selected=selected,seconds=reply['seconds'])
    for program in programs(graph,selected):
        if left()<1 or len(record['checks'])>=cap:
            break
        native=check(program['body'],min(25,left()))
        won=native['accepted'] and left()>=0
        record['checks'].append(dict(hash=base.digest(program['body']),edges=program['edges'],**native))
        if won:
            record.update(accepted=True,program=program)
            break
    record['seconds']=limit-left()
    return record


def scan(meta,portfolio):
    spaces={}
    with sc.masked_project() as masking:
        engine=search.Interfaces(sc.Catalog('cortenmm',tasks=list(meta.values())))
        for k,row in meta.items():
            if k in portfolio:
                continue
            tick=time.monotonic()
            d=engine.cat.target_by_pos[row['file'],row['line'],row['name']]
            if sc.p.arg(d.node,'body').text.strip(b'{} \r\n\t'):
                raise ValueError('Unmasked body')
            graph=search.prepare(engine,d)
            spaces[k]=(graph,time.monotonic()-tick)
    cards=[k for k,(g,_) in spaces.items() if g and g['question']]
    # Spread the eight available questions across source files before repeating a file.
    schedule=[]
    while cards and len(schedule)<8:
        seen=set()
        for k in sorted(cards,key=lambda k:base.digest(k)):
            if meta[k]['file'] in seen:
                continue
            schedule.append(k);seen.add(meta[k]['file']);cards.remove(k)
            if len(schedule)>=8:
                break
    return spaces, schedule, dict(masking)


def native(mode):
    sc.p.rep.environment()
    meta={r['id']:r for r in sc.inventory('cortenmm')}
    portfolio=crate.initial_bodies()
    spaces,schedule,mask=scan(meta,portfolio)
    screen=dict(mask=mask,schedule=schedule,groups={k:g['labels'] if g else [] for k,(g,_) in spaces.items()})
    path=OUT/'native-screen.json'
    if path.exists() and read(path)!=screen:
        raise ValueError('Frozen search space changed')
    dump(path,screen)
    live=base.prior.r.parent.prompt_service('native',OUT) if mode=='model' else None
    def run(k):
        dest=OUT/('native-'+mode)/(base.digest(k)[:20]+'.json')
        if dest.exists():
            return read(dest)
        g,setup=spaces[k]
        if mode=='model' and k not in schedule:
            return read(OUT/'native-static'/dest.name)
        if g:
            tick=time.monotonic()
            with sc.scratch() as folder:
                root=Path(folder);sc.copy_source(root)
                def check(body,sec):
                    start=time.monotonic()
                    crate.install(root,sc.p.SRC,{**portfolio,k:body},meta)
                    try:
                        res=sc.p.verify(root,meta[k]['file'],meta[k]['name'],timeout=max(0.1,sec-(time.monotonic()-start)))
                    except subprocess.TimeoutExpired:
                        res=dict(verified=False,summary='timeout',errors=[])
                    return dict(accepted=res['verified'],summary=res['summary'],
                                messages=list(dict.fromkeys(e['message'] for e in res['errors']))[:4])
                rec=solve(g,setup+time.monotonic()-tick,160,check,live)
        else:
            rec=dict(eligible=False,accepted=False,checks=[],seconds=setup)
        rec['task']=k
        dump(dest,rec)
        return rec
    with ThreadPoolExecutor(max_workers=2 if live else 4) as workers:
        records=list(workers.map(run,spaces))
    additions={}; attempts=[]
    for r in records:
        if r['accepted']:
            k=r['task']; body=r['program']['body']
            native,_=sc.trial('cortenmm',{**portfolio,**additions,k:body},meta)
            attempts.append(dict(task=k,native=native))
            if native['verified']:
                additions[k]=body
    final,_=sc.trial('cortenmm',{**portfolio,**additions},meta)
    assert final['verified']
    dump(OUT/('native-'+mode+'-joint.json'),dict(incoming=len(portfolio),n=len(meta),added=additions,
         eligible=sum(r['eligible'] for r in records),local_wins=sum(r['accepted'] for r in records),
         checks=sum(len(r['checks']) for r in records),simultaneous=len(portfolio)+len(additions),attempts=attempts,final=final))


def native_controls():
    sc.p.rep.environment()
    joint=read(OUT/'native-model-joint.json')
    meta={r['id']:r for r in sc.inventory('cortenmm')}
    active={**crate.initial_bodies(),**joint['added']}
    rows=[]
    for k in joint['added']:
        name=base.digest(k)[:20]+'.json'
        path=OUT/'native-model'/name
        record=read(path if path.exists() else OUT/'native-static'/name)
        controls={}
        for side in ('producer','consumer'):
            check,_=sc.trial('cortenmm',{**active,k:record['program'][side]},meta)
            controls[side]=check
        rows.append(dict(task=k,controls=controls))
    dump(OUT/'native-controls.json',rows)


def transfer(prepare=None, output=OUT, prefix=OUT, programs=search.programs, endpoints=False, rows=None, official=None):
    old=panel.old
    if rows is None:
        rows=read(panel.RUN/'panel.json')['rows']
    obtain=base.prior.r.parent.prompt_service('transfer',output)
    def one(row):
        name=row['task']+'.json'
        dest=output/'transfer'/name
        if dest.exists():
            return read(dest)
        raw=sc.source(row,'holdout')
        prior=prefix/'transfer-prior'/name
        if not prior.exists():
            if prefix!=output:
                raise FileNotFoundError(prior)
            dump(prior,old.deployment(row,raw,obtain,300))
        prev=read(prior)
        assert prev['source_sha256']==old.sha256(raw).hexdigest()
        rec=dict(task=row['task'],group=row['group'],prior=prev['accepted'],seconds=prev['seconds'],combined=False)
        if prev['accepted']:
            lo,hi=prev['region']
            orig=(raw[:lo]+prev['body'].encode()+raw[hi:]).decode()
            check=sc.ext.verify_one(raw.decode(),orig,90)
            rec.update(combined=bool(check['accepted'] and prev['seconds']<=300),replay=check)
        elif prev['seconds']<299:
            def attempt(service):
                start=time.monotonic()
                cat=sc.Catalog.from_extracted(raw,sc.ext.LIBRARY)
                d=sc.ext.target_of(cat,row)
                graph=prepare(cat,d) if prepare else search.prepare(search.Interfaces(cat),d)
                def check(body,seconds):
                    modified=search.factors.source(raw,graph['space'],body)
                    result=sc.ext.verify_one(raw.decode(),modified,seconds)
                    return dict(accepted=result['accepted'],native=result)
                return solve(graph,prev['seconds']+time.monotonic()-start,300,check,service,programs=programs)
            result=attempt(obtain)
            rec.update(edge=result,seconds=result['seconds'])
            if result['accepted']:
                def recorded(q,_):
                    path=output/'transfer-answers'/(base.digest(q)+'.json')
                    return read(path) if path.exists() else None
                replay=attempt(recorded)
                rec['replay']={'accepted':replay['accepted'],'seconds':replay['seconds'],
                               'same':replay.get('program')==result['program']}
                rec['combined']=bool(replay['accepted'] and rec['replay']['same'])
                if endpoints and rec['combined']:
                    cat=sc.Catalog.from_extracted(raw,sc.ext.LIBRARY)
                    body=sc.p.arg(sc.ext.target_of(cat,row).node,'body')
                    rec['sides']={}
                    for side in ('producer','consumer'):
                        short=raw[:body.start_byte]+result['program'][side].encode()+raw[body.end_byte:]
                        rec['sides'][side]=sc.ext.verify_one(raw.decode(),short.decode(),90)
            if result['question']:
                rec['empty']=attempt(None)['accepted']
        if official is False:
            rec.update(official=None,service=None)
        else:
            other=read((official or prefix/'official')/name)
            rec.update(official=bool(other['accepted'] and other['replay']['accepted'] and other['seconds']<=300),
                       service=other['service'])
        dump(dest,rec)
        return rec
    with ThreadPoolExecutor(max_workers=2) as workers:
        records=list(workers.map(one,rows))
    dump(output/'transfer-scores.json',dict(n=len(rows),prior=sum(r['prior'] for r in records),
         ours=sum(r['combined'] for r in records),official=None if official is False else sum(r['official'] for r in records),
         service=None if official is False else sum(r['service'] for r in records),added=[r['task'] for r in records if r['combined'] and not r['prior']],
         eligible=sum(bool(r.get('edge',{}).get('eligible')) for r in records)))


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('action',choices=('static','model','controls','transfer'))
    mode=parser.parse_args().action
    if mode=='transfer':
        transfer()
    elif mode=='controls':
        native_controls()
    else:
        native(mode)
