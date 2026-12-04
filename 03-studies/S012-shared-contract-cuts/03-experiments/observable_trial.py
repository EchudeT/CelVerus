"""Score pointwise decompositions and independently solved child cuts at the original function."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import json
import subprocess
import time

import factor_trial as old
import observable_cuts as cuts
import observable_graph as graph_search

sc,read,dump=old.sc,old.read,old.dump
OUT=sc.p.STUDY/'04-results/20261120-015/01-outputs'


def build_graph(cat,t,s,first):
    graph=cuts.build(cat,t,s,old.replies(s,first))
    for v in graph['items']:
        v['question']=cuts.question(graph,v)
    return graph


def prepare(g):
    table=read(old.OUT/(g+'-spaces.json'));first=old.complete_bank(g)
    jobs=read(old.OUT/(g+'-jobs.json'));graphs={}
    def one(cat,t,k):
        tick=time.monotonic()
        result=build_graph(cat,t,table[k],first)
        result['seconds']=time.monotonic()-tick
        graphs[k]=result
    if g=='cortenmm':
        with sc.masked_project():
            cat=sc.Catalog(g)
            for m in cat.tasks:
                if m['id'] in jobs:
                    one(cat,cat.target_by_pos[m['file'],m['line'],m['name']],m['id'])
    else:
        for row in old.base.old.rows(g):
            k=row['task']
            if k in jobs:
                raw=sc.source(row,'development' if g=='development' else 'holdout')
                cat=sc.Catalog.from_extracted(raw,sc.ext.LIBRARY)
                one(cat,sc.ext.target_of(cat,row),k)
    schedule=[];seen=set()
    ranked={}
    for k,graph in graphs.items():
        choices=[]
        for i,item in enumerate(graph['items']):
            q=item.get('question')
            if q and old.solver.digest(q) not in first:
                priority=(int(item['role']=='observation'),int(bool(item['fac']['slice'])),int(item['role']=='cut'),-len(q))
                choices.append((priority,i,q))
        ranked[k]=sorted(choices,key=lambda z:(tuple(-v for v in z[0]),z[1]))
    cap={'development':65,'new':28,'cortenmm':12}[g]
    for row in range(4):
        for k in jobs:
            if row<len(ranked[k]) and len(schedule)<cap:
                _,i,q=ranked[k][row]
                h=old.solver.digest(q)
                if h not in seen:
                    seen.add(h);schedule.append(dict(task=k,node=i,hash=h))
    dump(OUT/(g+'-graphs.json'),graphs)
    dump(OUT/(g+'-questions.json'),schedule)
    print(g,'graphs',len(graphs),'cards',len(schedule),flush=True)


def ask(g):
    graphs=read(OUT/(g+'-graphs.json'))
    folder=OUT/(g+'-answers');folder.mkdir(exist_ok=True)
    def one(job):
        k,i=job['task'],job['node']
        graph=graphs[k]; item=graph['items'][i]; q=item['question']
        path=folder/(job['hash']+'.json')
        if path.exists():
            return
        assert old.solver.digest(q)==job['hash']
        tick=time.monotonic();r=dict(task=k,node=i,question=q,plans=[])
        try:
            a=sc.ext.pivot_search.api.call(sc.ext.MODEL,[dict(role='user',content=q)],4000,'low',100)
            r['response']={v:a.get(v) for v in ('status','returned_model','text','usage')}
            if a.get('status')=='completed' and a.get('returned_model')==sc.ext.MODEL:
                r['plans']=old.shape.decode(graph['space'],item['fac'],q,old.base.payload(a['text']))
            r['status']='valid' if r['plans'] else 'no_valid_plan'
        except Exception as e:
            r.update(status='service',reason=type(e).__name__)
        r['seconds']=time.monotonic()-tick
        dump(path,r)
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(one,read(OUT/(g+'-questions.json'))))


def bank(g):
    assigned={v['hash'] for v in read(OUT/(g+'-questions.json'))}
    while True:
        paths={p.stem:p for p in (OUT/(g+'-answers')).glob('*.json')}
        if assigned<=paths.keys():
            return {h:read(p) for h,p in paths.items()}
        time.sleep(3)


def replies(graph,answers):
    out={};seen=set()
    for i,v in enumerate(graph['items']):
        q=cuts.question(graph,v)
        h=old.solver.digest(q) if q else ''
        if h in answers and q==answers[h]['question']:
            rec=dict(answers[h])
            if h in seen:
                rec['seconds']=0
            seen.add(h);out[i]=rec
    return out


def native(raw,graph,answers,limit,cost):
    s=graph['space'];original=raw.decode()
    def check(fac,body,seconds):
        projected=old.shape.source(raw,s,s['base'],fac) if fac else original
        candidate=old.shape.source(raw,s,body,fac)
        return sc.ext.verify_one(projected,candidate,seconds)
    r=graph_search.search(graph,replies(graph,answers),check,limit,cost+graph['seconds'],60 if limit>300 else 30)
    if r['stage']:
        r['replay']=sc.ext.verify_one(original,old.shape.source(raw,s,r['body']),90)
        assert r['replay']['accepted']
    return r


def evaluate(g):
    graphs=read(OUT/(g+'-graphs.json'));answers=bank(g)
    parent_assign={v['hash'] for v in read(old.OUT/(g+'-questions.json'))}
    while True:
        records={p.stem:read(p) for p in (old.OUT/g).glob('*.json')}
        cert_file=old.OUT/(g+'-full-replays.json')
        parent_replays={v['task']:v for v in read(cert_file)} if cert_file.exists() else {}
        wins={k for k,r in records.items() if r['stage'] in ('static','model')}
        if len(records)==len(old.base.old.rows(g)) and all('answers_available' in x for x in records.values()) and wins==set(parent_replays):
            break
        time.sleep(3)
    folder=OUT/g;folder.mkdir(exist_ok=True)
    def one(row):
        k=row['task'];dest=folder/(k+'.json');earlier=read(old.OUT/g/(k+'.json'))
        if graphs.get(k):
            s=graphs[k]['space']
            expected={old.solver.digest(f['question']) for f in s['factors'] if f.get('question')}&parent_assign
            assert expected==set(earlier['answers_available'])
        won=parent_replays[k]['ours'] if k in parent_replays else earlier['ours']
        if dest.exists():
            return
        if won or k not in graphs or earlier['charged']>=old.base.LIMIT[g]:
            rec=dict(stage='prior' if won else None,charged=earlier['charged'],solved=[],checks=[])
        else:
            raw=sc.source(row,'development' if g=='development' else 'holdout')
            rec=native(raw,graphs[k],answers,old.base.LIMIT[g],earlier['charged'])
        rec.update(task=k,group=row['group'],ours=bool(rec['stage']),external=earlier['external'],service=earlier['service'])
        dump(dest,rec)
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(one,old.base.old.rows(g)))


def source_search(row,raw,banks,limit):
    first=old.source_search(row,raw,banks,limit)
    if first['combined'] or first['charged_seconds']>=limit:
        return first
    tick=time.monotonic()
    cat=sc.Catalog.from_extracted(raw,sc.ext.LIBRARY);t=sc.ext.target_of(cat,row)
    s=old.shape.build(cat,t)
    if s:
        graph=build_graph(cat,t,s,banks.get('factors',{}))
        graph['seconds']=time.monotonic()-tick
        r=native(raw,graph,banks.get('observations',{}),limit,first['charged_seconds'])
        first['charged_seconds']=r['charged']
        if r['stage']:
            first.update(combined=True,stage='observations-'+r['stage'],body=r['body'],region=s['region'],
                         method=r['method'],replay=r['replay'])
    return first


def replay(g):
    banks=read(old.OUT/(g+'-bank.json'));banks['observations']=bank(g)
    dump(OUT/(g+'-bank.json'),banks)
    def one(row):
        k=row['task'];v=read(OUT/g/(k+'.json'))
        if v['stage'] not in ('model','static'):
            return None
        raw=sc.source(row,'development' if g=='development' else 'holdout')
        a=source_search(row,raw,banks,old.base.LIMIT[g])
        return dict(task=k,ours=a['combined'],stage=a.get('stage'),method=a.get('method'),charged=a['charged_seconds'],
                    match=a.get('body')==v.get('body'),native=a.get('replay'))
    with ThreadPoolExecutor(max_workers=2) as pool:
        out=[v for v in pool.map(one,old.base.old.rows(g)) if v is not None]
    dump(OUT/(g+'-full-replays.json'),out)
    print(g,[(v['task'],v['stage']) for v in out],flush=True)


def repository():
    g='cortenmm';sc.p.rep.environment()
    graphs=read(OUT/(g+'-graphs.json'));answers=bank(g)
    incoming={**old.previous(g),**read(old.OUT/'cortenmm-additions.json')}
    meta={m['id']:m for m in sc.inventory(g)}
    folder=OUT/g;folder.mkdir(exist_ok=True)
    def one(k):
        dest=folder/(old.solver.digest(k)[:22]+'.json')
        if dest.exists():
            return read(dest)
        graph=graphs[k];s=graph['space'];m=meta[k];raw=(sc.p.SRC/m['file']).read_bytes()
        with sc.scratch() as tmp:
            work=Path(tmp);sc.copy_source(work)
            def check(fac,body,sec):
                (work/m['file']).write_bytes(old.shape.source(raw,s,body,fac).encode())
                tick=time.monotonic()
                try:
                    v=sc.p.verify(work,m['file'],m['name'],timeout=sec)
                    return dict(accepted=v['verified'],timeout=False,seconds=time.monotonic()-tick)
                except subprocess.TimeoutExpired:
                    return dict(accepted=False,timeout=True,seconds=time.monotonic()-tick)
            r=graph_search.search(graph,replies(graph,answers),check,160,graph['seconds'],25)
        r['task']=k;dump(dest,r)
        return r
    with ThreadPoolExecutor(max_workers=2) as pool:
        checks=list(pool.map(one,[k for k in graphs if k not in incoming]))
    added={}
    for r in checks:
        if r['stage'] and sc.trial(g,{**incoming,**added,r['task']:r['body']},meta)[0]['verified']:
            added[r['task']]=r['body']
    final,_=sc.trial(g,{**incoming,**added},meta)
    assert final['verified']
    dump(OUT/'cortenmm-bodies.json',{**incoming,**added})
    dump(OUT/'cortenmm-joint.json',dict(incoming=len(incoming),tested=len(checks),added=list(added),replay=final))


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('phase',choices=('prepare','ask','evaluate','replay','repository','file'))
    ap.add_argument('group')
    ap.add_argument('--target')
    ap.add_argument('--bank',type=Path)
    ap.add_argument('--seconds',type=int,default=300)
    a=ap.parse_args()
    if a.phase=='file':
        print(json.dumps(source_search(dict(task=a.target,group='file',benchmark='VeruSAGE-Bench'),
              Path(a.group).read_bytes(),read(a.bank) if a.bank else {},a.seconds),ensure_ascii=False,indent=2))
    elif a.phase=='repository':
        repository()
    else:
        dict(prepare=prepare,ask=ask,evaluate=evaluate,replay=replay)[a.phase](a.group)
