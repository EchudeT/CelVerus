"""Evaluate scoped trigger covers and one-hole repairs after the focused search."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json
import time

import focused_portfolio as lower
import focused_trial as base
import scoped_triggers as triggers

sc,read,dump=base.sc,base.read,base.dump
OUT=sc.p.STUDY/'04-results/20261120-013/01-outputs'


def previous(g):
    if g=='cortenmm':
        return {**base.previous(g),**read(base.OUT/'cortenmm-additions.json')}
    replay={a['task']:a for a in read(base.OUT/(g+'-full-replays.json'))}
    records={}
    for f in (base.OUT/g).glob('*.json'):
        r=read(f)
        if r['task'] in replay:
            r['ours']=replay[r['task']]['ours']
        records[r['task']]=r
    return records


def spent(g,k):
    return read(base.OUT/g/(k+'.json'))['charged']


RUN=base.Experiment(OUT,triggers,previous,spent)


def answer_bank(g):
    bank=read(base.prior.OUT/(g+'-bank.json'))
    for key,folder in [('focused',base.OUT),('triggers',OUT)]:
        bank[key]={p.stem:dict(response=a.get('response'),seconds=a['seconds'])
                   for p in (folder/(g+'-answers')).glob('*.json') if (a:=read(p))}
    return bank


def search(row,raw,bank,limit):
    earlier=lower.search(row,raw,bank,limit)
    used=earlier['charged_seconds']
    if earlier['combined'] or used>=limit:
        return earlier
    tick=time.monotonic()
    cat=sc.Catalog.from_extracted(raw,sc.ext.LIBRARY)
    space=triggers.build(cat,sc.ext.target_of(cat,row))
    if not space:
        earlier['charged_seconds']+=time.monotonic()-tick
        return earlier
    q=triggers.question(space)
    response,delay=lower.prior.source.response(bank,'triggers',q)
    plans=[]
    if response and response.get('status')=='completed' and response.get('returned_model')==sc.ext.MODEL:
        plans=triggers.decode(space,base.payload(response.get('text','')))
    space['prepare_seconds']=time.monotonic()-tick
    rec=base.run_space(raw,space,dict(plans=plans,seconds=delay),limit,used,solver=triggers)
    earlier['charged_seconds']=rec['charged']
    earlier['trigger_checks']=rec['checks']
    if rec['stage']:
        earlier.update(combined=True,static=rec['stage']=='static',stage='triggers-'+rec['stage'],
                       method='triggers',body=rec['body'],region=space['region'],replay=rec['replay'])
    return earlier


def replay(g):
    bank=answer_bank(g)
    dump(OUT/(g+'-bank.json'),bank)
    def one(r):
        v=read(OUT/g/(r['task']+'.json'))
        if v['stage'] not in ('static','model'):
            return None
        raw=sc.source(r,'development' if g=='development' else 'holdout')
        actual=search(r,raw,bank,base.LIMIT[g])
        return dict(task=r['task'],stage=actual.get('stage'),ours=actual['combined'],
                    charged=actual['charged_seconds'],match=actual.get('body')==v.get('body'),native=actual.get('replay'))
    with ThreadPoolExecutor(max_workers=2) as pool:
        rows=[r for r in pool.map(one,base.old.rows(g)) if r is not None]
    dump(OUT/(g+'-full-replays.json'),rows)
    print(g,[(r['task'],r['ours']) for r in rows],flush=True)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('phase',choices=('prepare','ask','static','evaluate','replay','repository','file'))
    ap.add_argument('group')
    ap.add_argument('--target')
    ap.add_argument('--bank',type=Path)
    ap.add_argument('--seconds',type=int,default=300)
    a=ap.parse_args()
    if a.phase=='file':
        print(json.dumps(search(dict(task=a.target,group='file',benchmark='VeruSAGE-Bench'),Path(a.group).read_bytes(),
                          read(a.bank) if a.bank else {},a.seconds),ensure_ascii=False,indent=2))
    elif a.phase in ('static','evaluate'):
        base.evaluate(a.group,a.phase=='static',RUN)
    elif a.phase=='repository':
        base.repository(RUN)
    elif a.phase=='replay':
        replay(a.group)
    else:
        (base.prepare if a.phase=='prepare' else base.ask)(a.group,RUN)
