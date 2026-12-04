"""Freeze source-derived menus before collecting any model answer or proof on the new cohort."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import argparse
import subprocess
import time

import scoped_run as sc
from proof_structure_audit import OUT,RUN
from quantified_interfaces import compile_space

p=sc.p
read=sc.read
REV_BASE=p.STUDY/'04-results/20261120-003/01-outputs/cortenmm-bodies.json'
BUDGET={'development':1200,'holdout':1200,'fresh':300}


def cohorts():
    return {**sc.cohorts(),'fresh':read(RUN/'fresh.json')}


def raw_for(row,group):
    return sc.source(row,'development' if group=='development' else 'holdout')


def schedule(group,spaces,eligible=None):
    offered=[(k,v) for k,v in spaces.items() if (eligible is None or k in eligible) and v and v['family']
             and len(v['family']['order'])>1 and len(v['family']['prompt'])<=1000]
    offered.sort(key=lambda kv:(-len(kv[1]['family']['order']),len(kv[1]['family']['prompt']),kv[0]))
    picked=[]
    seen=set()
    for k,v in offered:
        question=v['family']['prompt']
        if question not in seen:
            seen.add(question)
            picked.append(k)
        if len(picked)==8:
            break
    p.rep.dump(OUT/(group+'-schedule.json'),picked)


def prepare():
    for group,rows in cohorts().items():
        spaces={}
        for row in rows:
            start=time.monotonic()
            raw=raw_for(row,group)
            cat=sc.Catalog.from_extracted(raw,sc.ext.LIBRARY)
            t=sc.ext.target_of(cat,row)
            s=compile_space(cat,t)
            if s:
                body=p.arg(t.node,'body')
                s.update(lo=body.start_byte,hi=body.end_byte,mode=t.mode,prepare=time.monotonic()-start)
            spaces[row['task']]=s
        p.rep.dump(OUT/(group+'-spaces.json'),spaces)
        schedule(group,spaces)
    with sc.masked_project():
        cat=sc.Catalog('cortenmm')
        spaces={m['id']:compile_space(cat,cat.target_by_pos[m['file'],m['line'],m['name']]) for m in cat.tasks}
    incoming=read(REV_BASE)
    jobs=sorted((k for k,v in spaces.items() if v and k not in incoming),
                key=lambda k:(-spaces[k]['rules'],-spaces[k]['sites'],k))[:16]
    p.rep.dump(OUT/'cortenmm-spaces.json',spaces)
    p.rep.dump(OUT/'cortenmm-jobs.json',jobs)
    schedule('cortenmm',spaces,jobs)
    print('cohorts frozen',flush=True)


def ask(group):
    table=read(OUT/(group+'-spaces.json'))
    sched=read(OUT/(group+'-schedule.json'))
    dst=OUT/(group+'-answers.json')
    answers=read(dst) if dst.exists() else {}
    for k in sched:
        if k in answers:
            continue
        tick=time.monotonic()
        ans=sc.ext.choose(table[k]['family'])
        ans['seconds']=time.monotonic()-tick
        answers[k]=ans
        p.rep.dump(dst,answers)
    p.rep.dump(dst,answers)


def plans(s,answer):
    if not s:
        return []
    f=s['family']
    key=(answer or {}).get('choice',f['default']) if f else None
    opts=f['options'][key] if f else []
    return list(dict.fromkeys(x for x in [*s['core'],*opts] if x and len(x)<=80000))


def branch(group):
    table=read(OUT/(group+'-spaces.json'))
    answers=read(OUT/(group+'-answers.json'))
    folder=OUT/group
    folder.mkdir(exist_ok=True)
    old_defined=group!='fresh'
    def solve(row):
        k=row['task']
        dest=folder/(k+'.json')
        if dest.exists():
            return read(dest)
        raw=raw_for(row,group)
        s=table[k]
        original=raw.decode()
        old_result=read(sc.OUT/group/(k+'.json')) if old_defined else None
        incoming=False
        old_time=0
        if old_result:
            a=old_result['old']
            b=old_result['model']
            incoming=a['accepted'] or b['accepted']
            old_space=read(sc.OUT/(group+'-spaces.json'))[k]
            chosen=read(sc.OUT/(group+'-answers.json')).get(k,{})
            old_time=a['seconds']+(old_space or {}).get('seconds',0)+chosen.get('elapsed',0)+sum(v['seconds']+1 for v in b['checks'])
        initial=sc.ext.verify_one(original,original,90) if not old_defined else None
        if initial and initial['verifier_accepted']:
            raise RuntimeError('Fresh original passes: '+k)
        cache={}
        def check(answer):
            elapsed=(s or {}).get('prepare',0)+(answer or {}).get('seconds',0)
            tried=[]
            win=None
            for b in plans(s,answer):
                if elapsed+1>=BUDGET[group]:
                    break
                lo,hi=s['lo'],s['hi']
                body=raw[lo:hi].decode()
                insert=b[1:-1] if s['mode']=='proof' else 'proof '+b
                new='{\n'+insert+'\n'+body[1:]
                if b not in cache:
                    tick=time.monotonic()
                    native=sc.ext.verify_one(original,(raw[:lo]+new.encode()+raw[hi:]).decode(),min(35,BUDGET[group]-elapsed))
                    cache[b]=(native,time.monotonic()-tick)
                native,seconds=cache[b]
                elapsed+=seconds
                tried.append(dict(sha256=sha256(b.encode()).hexdigest(),**native))
                if native['accepted'] and elapsed<=BUDGET[group]:
                    win=new
                    break
            return dict(accepted=bool(win),elapsed=elapsed,checks=tried,body=win,
                        budgeted_addition=bool(win) and old_time+elapsed<=BUDGET[group])
        model=check(answers.get(k))
        static=check(None)
        result=dict(task=k,group=row['group'],old=incoming if old_defined else None,source_seconds=old_time,
                    external=old_result.get('external') if old_result else None,initial=initial,
                    model=model,static=static,region=[s['lo'],s['hi']] if s else None)
        p.rep.dump(dest,result)
        return result
    with ThreadPoolExecutor(max_workers=3) as pool:
        results=list(pool.map(solve,cohorts()[group]))
    print(group,Counter((r['old'],r['model']['accepted'],r['static']['accepted']) for r in results),flush=True)


def repository():
    p.rep.environment()
    tab=read(OUT/'cortenmm-spaces.json')
    ans=read(OUT/'cortenmm-answers.json')
    incoming=read(REV_BASE)
    meta={m['id']:m for m in sc.inventory('cortenmm')}
    folder=OUT/'cortenmm'
    folder.mkdir(exist_ok=True)
    def test(k):
        dest=folder/(sha256(k.encode()).hexdigest()[:20]+'.json')
        if dest.exists():
            return read(dest)
        s=tab[k]
        choices=plans(s,ans.get(k))
        bodies=list(dict.fromkeys(choices[:2]+choices[-2:]))
        rec=dict(task=k,body=None,checks=[])
        with sc.scratch() as temp:
            work=Path(temp)
            sc.copy_source(work)
            for b in bodies:
                sc.install(work,p.SRC,{k:b},meta)
                try:
                    outcome=p.verify(work,meta[k]['file'],meta[k]['name'],timeout=40)
                except subprocess.TimeoutExpired:
                    outcome=dict(verified=False,summary='timeout',errors=[])
                rec['checks'].append(dict(verified=outcome['verified'],summary=outcome['summary'],
                                          errors=[e['message'] for e in outcome['errors'][:2]]))
                if outcome['verified']:
                    rec['body']=b
                    break
        p.rep.dump(dest,rec)
        return rec
    with ThreadPoolExecutor(max_workers=4) as pool:
        rs=list(pool.map(test,read(OUT/'cortenmm-jobs.json')))
    updates={r['task']:r['body'] for r in rs if r['body']}
    bundle={**incoming,**updates}
    native,_=sc.trial('cortenmm',bundle,meta)
    if not native['verified']:
        bundle=dict(incoming)
        for k,b in sorted(updates.items()):
            if sc.trial('cortenmm',{**bundle,k:b},meta)[0]['verified']:
                bundle[k]=b
        native,_=sc.trial('cortenmm',bundle,meta)
    assert native['verified']
    p.rep.dump(OUT/'cortenmm-additions.json',{k:b for k,b in bundle.items() if k not in incoming})
    p.rep.dump(OUT/'cortenmm-result.json',dict(count=len(bundle),joint_new=sorted(bundle.keys()-incoming.keys()),
                independent=list(updates),jobs=len(rs),native=native))
    print('cortenmm',len(bundle),native['summary'],flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('action',choices=('prepare','development','holdout','fresh','cortenmm'))
    args=parser.parse_args()
    if args.action=='prepare':
        prepare()
    else:
        ask(args.action)
        if args.action=='cortenmm':
            repository()
        else:
            branch(args.action)
