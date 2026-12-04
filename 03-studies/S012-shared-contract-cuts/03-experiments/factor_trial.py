"""Paired full-function evaluation of independently certified local factors."""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import json
import subprocess
import time

import obligation_factors as shape
import proof_factor_search as solver
import trigger_trial as prior

base,sc,read,dump=prior.base,prior.sc,prior.read,prior.dump
OUT=sc.p.STUDY/'04-results/20261120-014/01-outputs'
CAP={'development':100,'new':35,'cortenmm':15}
REPO_LIMIT=160


def previous(g):
    if g=='cortenmm':
        return {**prior.previous(g),**read(prior.OUT/'cortenmm-additions.json')}
    items={f.stem:read(f) for f in (prior.OUT/g).glob('*.json')}
    for rec in read(prior.OUT/(g+'-full-replays.json')):
        items[rec['task']]['ours']=rec['ours']
    return items


def prepare(g):
    table={}
    old=previous(g)
    def pack(cat,t):
        start=time.monotonic()
        v=shape.build(cat,t,masked=g=='cortenmm')
        if v:
            for f in v['factors']:
                f['question']=shape.question(v,f)
            v['prepare_seconds']=time.monotonic()-start
        return v
    if g=='cortenmm':
        with sc.masked_project():
            cat=sc.Catalog(g)
            for m in cat.tasks:
                table[m['id']]=pack(cat,cat.target_by_pos[m['file'],m['line'],m['name']]) if m['id'] not in old else None
    else:
        for row in base.old.rows(g):
            k=row['task']
            if old[k]['ours']:
                table[k]=None
                continue
            raw=sc.source(row,'development' if g=='development' else 'holdout')
            cat=sc.Catalog.from_extracted(raw,sc.ext.LIBRARY)
            table[k]=pack(cat,sc.ext.target_of(cat,row))
    jobs=sorted((k for k,s in table.items() if s),key=lambda k:(-min(4,len(table[k]['factors'])),
                -len(set(' '.join(f['goal'] for f in table[k]['factors']).split())),solver.digest(k)))
    if g=='cortenmm':
        jobs=jobs[:8]
    cards=defaultdict(list)
    seen=set()
    for k in jobs:
        s=table[k]
        if g!='cortenmm' and old[k]['charged']+s['prepare_seconds']>=base.LIMIT[g]:
            continue
        for i,f in enumerate(s['factors']):
            q=f.get('question')
            if q and q not in seen:
                cards[k].append((i,q))
                seen.add(q)
    schedule=[]
    for depth in range(5):
        for k in jobs:
            if len(schedule)<CAP[g] and depth<len(cards[k]):
                i,q=cards[k][depth]
                schedule.append(dict(task=k,index=i,hash=solver.digest(q)))
    dump(OUT/(g+'-spaces.json'),table)
    dump(OUT/(g+'-questions.json'),schedule)
    dump(OUT/(g+'-jobs.json'),jobs)
    print(g,'pending',len(jobs),'cards',len(schedule),flush=True)


def ask(g):
    folder=OUT/(g+'-answers')
    folder.mkdir(exist_ok=True)
    table=read(OUT/(g+'-spaces.json'))
    def one(row):
        k,i=row['task'],row['index']
        s=table[k];f=s['factors'][i];q=f['question']
        assert row['hash']==solver.digest(q)
        dest=folder/(row['hash']+'.json')
        if dest.exists():
            return
        start=time.monotonic()
        rec=dict(task=k,index=i,question=q,plans=[])
        try:
            a=sc.ext.pivot_search.api.call(sc.ext.MODEL,[dict(role='user',content=q)],4000,'low',100)
            rec['response']={v:a.get(v) for v in ('text','status','returned_model','usage')}
            if a.get('status')=='completed' and a.get('returned_model')==sc.ext.MODEL:
                rec['plans']=shape.decode(s,f,q,base.payload(a['text']))
            rec['status']='valid' if rec['plans'] else 'no_valid_plan'
        except Exception as e:
            rec.update(status='service',reason=type(e).__name__)
        rec['seconds']=time.monotonic()-start
        dump(dest,rec)
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(one,read(OUT/(g+'-questions.json'))))


def answer_bank(g):
    return {p.stem:read(p) for p in (OUT/(g+'-answers')).glob('*.json')}


def replies(s,bank):
    values={}
    for i,f in enumerate(s['factors']):
        q=shape.question(s,f)
        if q:
            a=bank.get(solver.digest(q))
            if a and a['question']==q:
                values[i]=a
    return values


def search_file(raw,s,answers,limit,charged):
    full=raw.decode()
    def check(fac,body,seconds):
        modified=shape.source(raw,s,body,fac)
        original=shape.source(raw,s,s['base'],fac) if fac else full
        return sc.ext.verify_one(original,modified,seconds)
    v=solver.native_search(s,answers,check,limit,charged+s['prepare_seconds'],
                           max_checks=55 if limit>300 else 32)
    if v['stage']:
        patch=shape.source(raw,s,v['body'])
        v['replay']=sc.ext.verify_one(full,patch,90)
        assert v['replay']['accepted']
    return v


def complete_bank(g,wait=True):
    assigned={v['hash'] for v in read(OUT/(g+'-questions.json'))}
    while True:
        bank=answer_bank(g)
        if not wait or assigned<=bank.keys():
            return bank
        time.sleep(3)


def evaluate(g,ready=False):
    table=read(OUT/(g+'-spaces.json'))
    old=previous(g); bank=complete_bank(g,not ready)
    assigned={v['hash'] for v in read(OUT/(g+'-questions.json'))}
    folder=OUT/g
    folder.mkdir(exist_ok=True)
    def one(row):
        k=row['task'];dest=folder/(k+'.json');prev=old[k]
        hashes={solver.digest(f['question']) for f in table[k]['factors'] if f.get('question')} if table[k] else set()
        expected=sorted(hashes & assigned)
        if not set(expected)<=bank.keys():
            return
        if dest.exists():
            existing=read(dest)
            if existing.get('answers_available')==expected and existing.get('incoming_charged')==prev['charged']:
                return
        if prev['ours'] or not table[k] or prev['charged']>=base.LIMIT[g]:
            v=dict(stage='prior' if prev['ours'] else None,charged=prev['charged'],checks=[],solved=[],cuts=[])
        else:
            raw=sc.source(row,'development' if g=='development' else 'holdout')
            v=search_file(raw,table[k],replies(table[k],bank),base.LIMIT[g],prev['charged'])
        v.update(task=k,group=row['group'],ours=bool(v['stage']),external=prev['external'],service=prev['service'],
                 answers_available=expected,incoming_charged=prev['charged'])
        dump(dest,v)
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(one,base.old.rows(g)))


def source_search(row,raw,banks,limit):
    first=prior.search(row,raw,banks,limit)
    if first['combined'] or first['charged_seconds']>=limit:
        return first
    start=time.monotonic()
    cat=sc.Catalog.from_extracted(raw,sc.ext.LIBRARY)
    s=shape.build(cat,sc.ext.target_of(cat,row))
    if not s:
        first['charged_seconds']+=time.monotonic()-start
        return first
    a=replies(s,banks.get('factors',{}))
    s['prepare_seconds']=time.monotonic()-start
    rec=search_file(raw,s,a,limit,first['charged_seconds'])
    first['charged_seconds']=rec['charged']
    if rec['stage']:
        first.update(combined=True,static=rec['stage']=='static',stage='factor-'+rec['stage'],
                     method=rec['method'],body=rec['body'],region=s['region'],replay=rec['replay'])
    return first


def replay(g):
    banks=prior.answer_bank(g)
    banks['factors']=answer_bank(g)
    dump(OUT/(g+'-bank.json'),banks)
    rows=[r for r in base.old.rows(g) if read(OUT/g/(r['task']+'.json'))['stage'] in ('static','model')]
    def run(row):
        raw=sc.source(row,'development' if g=='development' else 'holdout')
        v=source_search(row,raw,banks,base.LIMIT[g])
        earlier=read(OUT/g/(row['task']+'.json'))
        return dict(task=row['task'],ours=v['combined'],stage=v.get('stage'),method=v.get('method'),
                    charged=v['charged_seconds'],match=v.get('body')==earlier['body'],native=v.get('replay'))
    with ThreadPoolExecutor(max_workers=2) as pool:
        rec=list(pool.map(run,rows))
    dump(OUT/(g+'-full-replays.json'),rec)
    print(g,[(v['task'],v['stage']) for v in rec],flush=True)


def repository():
    sc.p.rep.environment()
    g='cortenmm';old=previous(g)
    table=read(OUT/(g+'-spaces.json'));jobs=read(OUT/(g+'-jobs.json'));bank=complete_bank(g)
    meta={m['id']:m for m in sc.inventory(g)}
    folder=OUT/g;folder.mkdir(exist_ok=True)
    def one(k):
        dest=folder/(solver.digest(k)[:22]+'.json')
        required=sorted(solver.digest(f['question']) for f in table[k]['factors'] if f.get('question') and solver.digest(f['question']) in bank)
        if dest.exists() and read(dest).get('answers_available')==required:
            return read(dest)
        s=table[k];m=meta[k];raw=(sc.p.SRC/m['file']).read_bytes()
        assert raw[s['region'][0]:s['region'][0]+1]==b'{'
        with sc.scratch() as tmp:
            work=Path(tmp);sc.copy_source(work)
            def check(fac,body,seconds):
                (work/m['file']).write_bytes(shape.source(raw,s,body,fac).encode())
                tick=time.monotonic()
                try:
                    v=sc.p.verify(work,m['file'],m['name'],timeout=seconds)
                    return dict(accepted=v['verified'],timeout=False,seconds=time.monotonic()-tick)
                except subprocess.TimeoutExpired:
                    return dict(accepted=False,timeout=True,seconds=time.monotonic()-tick)
            v=solver.native_search(s,replies(s,bank),check,REPO_LIMIT,s['prepare_seconds'],max_checks=25)
        v['task']=k
        v['answers_available']=required
        dump(dest,v)
        return v
    with ThreadPoolExecutor(max_workers=2) as pool:
        checked=list(pool.map(one,jobs))
    winners={v['task']:v['body'] for v in checked if v['stage']}
    added=dict(winners)
    if not sc.trial(g,{**old,**added},meta)[0]['verified']:
        added={}
        for k,v in sorted(winners.items()):
            if sc.trial(g,{**old,**added,k:v},meta)[0]['verified']:
                added[k]=v
    final,_=sc.trial(g,{**old,**added},meta)
    assert final['verified']
    dump(OUT/'cortenmm-additions.json',added)
    dump(OUT/'cortenmm-joint.json',dict(incoming=len(old),jobs=jobs,local=list(winners),added=list(added),replay=final))
    print('joint',len(old)+len(added),flush=True)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('phase',choices=('prepare','ask','evaluate','ready','replay','repository','file'))
    ap.add_argument('group')
    ap.add_argument('--target')
    ap.add_argument('--bank',type=Path)
    ap.add_argument('--seconds',type=int,default=300)
    a=ap.parse_args()
    if a.phase=='file':
        print(json.dumps(source_search(dict(task=a.target,group='file',benchmark='VeruSAGE-Bench'),
              Path(a.group).read_bytes(),read(a.bank) if a.bank else {},a.seconds),ensure_ascii=False,indent=2))
    elif a.phase=='ready':
        evaluate(a.group,True)
    elif a.phase=='repository':
        repository()
    else:
        dict(prepare=prepare,ask=ask,evaluate=evaluate,replay=replay)[a.phase](a.group)
