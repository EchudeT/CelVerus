"""Apply focused proofs to the registered system files and the masked repository."""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from types import ModuleType
from typing import Callable
from hashlib import sha256
from pathlib import Path
import argparse
import json
import subprocess
import time

import focused_search as focus
import quantifier_path_trial as prior
import source_path_portfolio as system
from substitution_space import payload

sc,old,read,dump=prior.sc,prior.old,prior.read,prior.dump
OUT=sc.p.STUDY/'04-results/20261120-012/01-outputs'
GROUPS=('development','new','cortenmm')
LIMIT={'development':1200,'new':300,'cortenmm':150}


def fingerprint(s):
    return sha256(s.encode()).hexdigest()


def previous(g):
    if g=='cortenmm':
        return read(prior.OUT/'cortenmm-bodies.json')
    return {r['task']:r for r in read(prior.OUT/'paired-score.json')[g]['tasks']}


def spent(g,k):
    merged=previous(g)[k]
    if merged['ours']:
        return merged['charged']
    start=read(prior.source.OUT/g/(k+'.json'))['charged_seconds']
    path=read(prior.OUT/(g+'-model')/(k+'.json'))
    return start+path['seconds']


@dataclass(frozen=True)
class Experiment:
    output: Path
    solver: ModuleType
    previous: Callable
    spent: Callable


FOCUSED=Experiment(OUT,focus,previous,spent)


def prepare(g,run=FOCUSED):
    table={}
    def extract(cat,t):
        start=time.monotonic()
        space=run.solver.build(cat,t)
        if space:
            space['question']=run.solver.question(space)
            space['prepare_seconds']=time.monotonic()-start
        return space
    if g=='cortenmm':
        with sc.masked_project():
            cat=sc.Catalog(g)
            for m in cat.tasks:
                table[m['id']]=extract(cat,cat.target_by_pos[m['file'],m['line'],m['name']])
    else:
        for row in old.rows(g):
            raw=sc.source(row,'development' if g=='development' else 'holdout')
            cat=sc.Catalog.from_extracted(raw,sc.ext.LIBRARY)
            table[row['task']]=extract(cat,sc.ext.target_of(cat,row))
    incoming=run.previous(g)
    bins=defaultdict(list)
    for k,s in sorted(table.items()):
        if not s or not s['question']:
            continue
        if (k in incoming if g=='cortenmm' else incoming[k]['ours'] or run.spent(g,k)+s['prepare_seconds']>=LIMIT[g]):
            continue
        leaf=s['leaves'][s['focus']]
        project='/'.join(k.split('/')[:3]) if g=='cortenmm' else k.split('__')[0]
        rank=(len(leaf['bind'])+min(2,len(leaf['guards'])),int(leaf['kind']=='exists'),
              sum(bool(r['bind']) for r in leaf['rules']),-len(s['question']))
        bins[project].append((rank,k))
    for cohort in bins.values():
        cohort.sort(key=lambda x:(tuple(-y for y in x[0]),fingerprint(x[1])))
    schedule=[]
    seen=set()
    cap={'development':24,'new':8,'cortenmm':4}[g]
    while any(bins.values()) and len(schedule)<cap:
        for z in sorted(bins):
            if bins[z] and len(schedule)<cap:
                _,k=bins[z].pop(0)
                if table[k]['question'] not in seen:
                    seen.add(table[k]['question'])
                    schedule.append(k)
    dump(run.output/(g+'-spaces.json'),table)
    dump(run.output/(g+'-questions.json'),schedule)
    print(g,'spaces',sum(map(bool,table.values())),'questions',len(schedule),flush=True)


def ask(g,run=FOCUSED):
    table=read(run.output/(g+'-spaces.json'))
    folder=run.output/(g+'-answers')
    folder.mkdir(exist_ok=True)
    def one(k):
        s=table[k]
        q=s['question']
        file=folder/(fingerprint(q)+'.json')
        if file.exists():
            return
        start=time.monotonic()
        rec=dict(task=k,question=q,plans=[])
        try:
            ans=sc.ext.pivot_search.api.call(sc.ext.MODEL,[dict(role='user',content=q)],2700,'low',90)
            rec['response']={f:ans.get(f) for f in ('returned_model','status','text','usage')}
            if ans.get('status')=='completed' and ans.get('returned_model')==sc.ext.MODEL:
                rec['plans']=run.solver.decode(s,payload(ans['text']))
            rec['status']='valid' if rec['plans'] else 'no_valid_plan'
        except Exception as e:
            rec.update(status='service',reason=type(e).__name__)
        rec['seconds']=time.monotonic()-start
        dump(file,rec)
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(one,read(run.output/(g+'-questions.json'))))


def reply(g,space,run=FOCUSED):
    if space and space.get('question'):
        file=run.output/(g+'-answers')/(fingerprint(space['question'])+'.json')
        if file.exists():
            return read(file)
    return dict(plans=[],seconds=0)


def run_space(raw,space,answer,limit,prior_cost,static_receipt=None,solver=focus):
    rec=dict(stage=None,checks=[],charged=prior_cost)
    if not space:
        return rec
    original=raw.decode()
    lo,hi=space['region']
    start=time.monotonic()
    charged=prior_cost+space['prepare_seconds']
    seen=set()
    if static_receipt is not None:
        if static_receipt['stage']:
            return static_receipt
        charged=static_receipt['charged']
        rec['checks']=list(static_receipt['checks'])
        seen={check['sha256'] for check in rec['checks']}
    for kind in (('model',) if static_receipt is not None else ('static','model')):
        if kind=='model':
            charged+=answer['seconds']
        plans=answer['plans'] if kind=='model' else None
        for body in solver.packages(space,plans):
            h=fingerprint(body)
            if h in seen:
                continue
            left=limit-charged-(time.monotonic()-start)
            if left<1:
                break
            seen.add(h)
            patch=(raw[:lo]+body.encode()+raw[hi:]).decode()
            v=sc.ext.verify_one(original,patch,min(left,30))
            rec['checks'].append(dict(stage=kind,sha256=h,accepted=v['accepted'],timeout=v['timeout'],seconds=v['seconds']))
            if v['accepted'] and charged+time.monotonic()-start<=limit:
                rec.update(stage=kind,body=body,charged=charged+time.monotonic()-start)
                rec['replay']=sc.ext.verify_one(original,patch,90)
                assert rec['replay']['accepted']
                return rec
    rec['charged']=charged+time.monotonic()-start
    return rec


def evaluate(g,static_only=False,run=FOCUSED):
    folder=run.output/(g+'-static' if static_only else g)
    folder.mkdir(exist_ok=True)
    table=read(run.output/(g+'-spaces.json'))
    incoming=run.previous(g)
    def one(row):
        k=row['task']
        dest=folder/(k+'.json')
        if dest.exists():
            return
        r=incoming[k]
        if r['ours']:
            rec=dict(stage='prior',checks=[],charged=r['charged'])
        else:
            earlier=run.spent(g,k)
            raw=sc.source(row,'development' if g=='development' else 'holdout')
            static_file=run.output/(g+'-static')/(k+'.json')
            static=read(static_file) if not static_only and static_file.exists() else None
            ans=dict(plans=[],seconds=0) if static_only else reply(g,table[k],run)
            rec=run_space(raw,table[k],ans,LIMIT[g],earlier,static,run.solver)
        rec.update(task=k,group=row['group'],ours=bool(rec['stage']),external=r['external'],service=r['service'])
        dump(dest,rec)
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(one,old.rows(g)))


def repository(run=FOCUSED):
    g='cortenmm'
    sc.p.rep.environment()
    table=read(run.output/(g+'-spaces.json'))
    incoming=run.previous(g)
    meta={m['id']:m for m in sc.inventory(g)}
    keys=sorted((k for k,s in table.items() if s and k not in incoming),
                key=lambda k:(not bool(reply(g,table[k],run)['plans']),-len(table[k]['leaves'][table[k]['focus']]['bind']),fingerprint(k)))
    accepted={}
    checks={}
    for k in keys[:8]:
        s=table[k]
        ans=reply(g,s,run)
        checks[k]=[]
        with sc.scratch() as temp:
            work=Path(temp)
            sc.copy_source(work)
            start=time.monotonic()
            seen=set()
            passed=False
            for stage,plans in [('static',None),('model',ans['plans'])]:
                for body in run.solver.packages(s,plans):
                    remaining=LIMIT[g]-s['prepare_seconds']-(ans['seconds'] if stage=='model' else 0)-(time.monotonic()-start)
                    if remaining<1 or body in seen:
                        continue
                    seen.add(body)
                    sc.install(work,sc.p.SRC,{k:body},meta)
                    try:
                        v=sc.p.verify(work,meta[k]['file'],meta[k]['name'],timeout=min(30,remaining))
                    except subprocess.TimeoutExpired:
                        v=dict(verified=False,summary='timeout')
                    checks[k].append(dict(stage=stage,verified=v['verified'],summary=v['summary']))
                    if v['verified'] and sc.trial(g,{**incoming,**accepted,k:body},meta)[0]['verified']:
                        accepted[k]=body
                        passed=True
                        break
                if passed:
                    break
    final,_=sc.trial(g,{**incoming,**accepted},meta)
    assert final['verified']
    dump(run.output/'cortenmm-additions.json',accepted)
    dump(run.output/'cortenmm-joint.json',dict(incoming=len(incoming),eligible=len(keys),checks=checks,added=list(accepted),replay=final))
    print('joint',len(incoming)+len(accepted),flush=True)


def full_replay(g):
    """Run the deployable preceding and focused stages on the original input for each new certificate."""
    import focused_portfolio
    bank=read(prior.OUT/(g+'-bank.json'))
    bank['focused']={p.stem:dict(response=a.get('response'),seconds=a['seconds'])
                     for p in (OUT/(g+'-answers')).glob('*.json') if (a:=read(p))}
    rows=[]
    for r in old.rows(g):
        v=read(OUT/g/(r['task']+'.json'))
        if v['stage'] in ('static','model'):
            rows.append(r)
    def one(r):
        raw=sc.source(r,'development' if g=='development' else 'holdout')
        result=focused_portfolio.search(r,raw,bank,LIMIT[g])
        return dict(task=r['task'],stage=result.get('stage'),ours=result['combined'],
                    charged=result['charged_seconds'],match=result.get('body')==read(OUT/g/(r['task']+'.json')).get('body'),
                    native=result.get('replay'))
    with ThreadPoolExecutor(max_workers=2) as pool:
        records=list(pool.map(one,rows))
    dump(OUT/(g+'-full-replays.json'),records)
    print(g,'new replay',[(x['task'],x['ours']) for x in records],flush=True)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('phase',choices=('prepare','ask','static','evaluate','replay','repository'))
    ap.add_argument('group',choices=GROUPS)
    args=ap.parse_args()
    if args.phase=='repository':
        repository()
    elif args.phase=='static':
        evaluate(args.group,True)
    elif args.phase=='replay':
        full_replay(args.group)
    else:
        dict(prepare=prepare,ask=ask,evaluate=evaluate)[args.phase](args.group)
