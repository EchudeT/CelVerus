"""Evaluate scoped contract instantiation on development, disjoint systems tasks, and a complete crate."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import time

import extracted_pair as ext
import path_induction as p
from blind_system import masked_project
from scoped_relations import build
from system_native import copy_source, scratch
from witness_index import Catalog
from witness_native import install, inventory, trial

RUN=p.STUDY/'04-results/20261120-001'
OUT=RUN/'01-outputs'
OLD=ext.OUT
HEADER=('#![cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]\n'
        '#![verifier::deprecated_postcondition_mut_ref_style(true)]\n')
read=ext.read


def cohorts():
    dev=[r for r in read(ext.RUN/'cohort.json') if r['benchmark']=='VeruSAGE-Bench']
    return {'development':dev, 'holdout':read(RUN/'holdout.json')}


def source(row,group):
    raw=ext.source(row)
    return (HEADER+raw.decode().replace('\r\n','\n')).encode() if group=='holdout' else raw


def prepare():
    for group,rows in cohorts().items():
        table={}
        for row in rows:
            tick=time.monotonic()
            raw=source(row,group)
            cat=Catalog.from_extracted(raw,ext.LIBRARY)
            target=ext.target_of(cat,row)
            space=build(cat,target) if target else None
            if space:
                body=p.arg(target.node,'body')
                space.update(start=body.start_byte,end=body.end_byte,seconds=time.monotonic()-tick)
            table[row['task']]=space
        p.rep.dump(OUT/(group+'-spaces.json'),table)
    with masked_project():
        cat=Catalog('cortenmm')
        table={m['id']:build(cat,cat.target_by_pos[m['file'],m['line'],m['name']]) for m in cat.tasks}
        p.rep.dump(OUT/'cortenmm-spaces.json',table)
    for group in ('development','holdout','cortenmm'):
        tab=read(OUT/(group+'-spaces.json'))
        eligible=[k for k,s in tab.items() if s and s['family']]
        selected=[]
        seen=set()
        for k in sorted(eligible,key=lambda k:(len(tab[k]['family']['prompt']),sha256(k.encode()).hexdigest())):
            card=tab[k]['family']['prompt']
            if card not in seen:
                selected.append(k)
                seen.add(card)
            if len(selected)==8:
                break
        p.rep.dump(OUT/(group+'-schedule.json'),selected)
        print(group,'targets',len(tab),'spaces',sum(bool(s) for s in tab.values()),'ambiguous',len(eligible),'scheduled',len(selected),flush=True)


def ask(group):
    table=read(OUT/(group+'-spaces.json'))
    schedule=read(OUT/(group+'-schedule.json'))
    out=OUT/(group+'-answers.json')
    answers=read(out) if out.exists() else {}
    pending=[k for k in schedule if k not in answers]
    def query(k):
        start=time.monotonic()
        ans=ext.choose(table[k]['family'])
        ans['elapsed']=round(time.monotonic()-start,3)
        return k,ans
    with ThreadPoolExecutor(max_workers=2) as pool:
        for key,answer in pool.map(query,pending):
            answers[key]=answer
            p.rep.dump(out,answers)
    p.rep.dump(out,answers)
    print(group,'model',dict(Counter(a['status'] for a in answers.values())),flush=True)


def packages(space,answer):
    if not space:
        return []
    family=space['family']
    if family:
        chosen=(answer or {}).get('choice',family['default'])
        bodies=[*space['common'],*family['options'][chosen]]
    else:
        bodies=space['core']
    return list(dict.fromkeys(b for b in bodies if b and len(b)<=24000))


def original_menu(row, raw):
    space=ext.make_space(row,raw)
    bodies=[r['body'] for r in space['core']]
    eligible=[f for f in space['families'] if len(f['order'])>1 and len(f['prompt'])<=900]
    asked=min(eligible,key=lambda f:(-len(f['order']),len(f['prompt']),f['kind']),default=None)
    answer=ext.choose(asked) if asked else {}
    for f in space['families']:
        key=answer.get('choice',f['default']) if f is asked else f['default']
        bodies.extend(f['options'][key])
    return space,list(dict.fromkeys(bodies)),answer


def run_extracted(group):
    rows=cohorts()[group]
    table=read(OUT/(group+'-spaces.json'))
    answers=read(OUT/(group+'-answers.json'))
    ext_scores={r['task']:r for r in read(OLD/'paired.json')} if group=='development' else {}
    def solve(row):
        k=row['task']
        dest=OUT/group/(k+'.json')
        if dest.exists():
            return read(dest)
        raw=source(row,group)
        s=table[k]
        def check(body,lo,hi,seconds):
            candidate=(raw[:lo]+body.encode()+raw[hi:]).decode()
            return ext.verify_one(raw.decode(),candidate,seconds)
        if group=='development':
            prev=read(OLD/'tasks'/(k+'.json'))
            old=dict(accepted=prev['accepted'],seconds=prev['seconds'],checks=len(prev['checks']))
        else:
            start=time.monotonic()
            old_space,bodies,answer=original_menu(row,raw)
            old=dict(accepted=False,checks=0,answer=answer)
            for body in bodies:
                remain=ext.LIMIT-(time.monotonic()-start)
                if remain<1:
                    break
                result=check(body,old_space['start'],old_space['end'],remain)
                old['checks']+=1
                if result['accepted'] and time.monotonic()-start<=ext.LIMIT:
                    old.update(accepted=True,body=body,region=[old_space['start'],old_space['end']])
                    break
            old['seconds']=round(time.monotonic()-start,3)
        if s:
            lo,hi=s['start'],s['end']
            original=raw[lo:hi]
        cache={}
        def execute(answer):
            checks=[]
            elapsed=old['seconds']+(s or {}).get('seconds',0)+(answer or {}).get('elapsed',0)
            for generated in packages(s,answer):
                if elapsed>=ext.LIMIT-1:
                    break
                if generated not in cache:
                    # Keep all original executable and ghost statements in a partially annotated target.
                    b=generated if not original.strip(b'{} \t\r\n') else generated[:-1]+'\n'+original[1:].decode()
                    begin=time.monotonic()
                    native=check(b,lo,hi,ext.LIMIT-elapsed)
                    cache[generated]=(b,native,time.monotonic()-begin)
                b,native,seconds=cache[generated]
                elapsed+=seconds
                checks.append(dict(body_sha256=sha256(b.encode()).hexdigest(),**native))
                if native['accepted'] and elapsed<=ext.LIMIT:
                    return dict(accepted=True,body=b,region=[lo,hi],checks=checks)
            return dict(accepted=False,checks=checks)
        model=execute(answers.get(k))
        static=execute(None)
        result=dict(task=k,old=old,model=model,static=static,external=ext_scores.get(k,{}).get('baseline'))
        p.rep.dump(dest,result)
        return result
    (OUT/group).mkdir(exist_ok=True)
    with ThreadPoolExecutor(max_workers=2) as pool:
        result=list(pool.map(solve,rows))
    stats=dict(total=len(result),old=sum(r['old']['accepted'] for r in result),
               model=sum(r['model']['accepted'] or r['old']['accepted'] for r in result),
               static=sum(r['static']['accepted'] or r['old']['accepted'] for r in result),
               model_branch=sum(r['model']['accepted'] for r in result))
    p.rep.dump(OUT/(group+'-result.json'),stats)
    print(group,stats,flush=True)


def run_crate():
    tab=read(OUT/'cortenmm-spaces.json')
    answers=read(OUT/'cortenmm-answers.json')
    incoming=read(OLD.parent.parent/'20261119-021/01-outputs/bodies.json')
    evaluate_crate(tab,answers,incoming,OUT)


def evaluate_crate(tab,answers,incoming,out_dir):
    meta={m['id']:m for m in inventory('cortenmm')}
    def solve(k):
        dest=out_dir/'cortenmm'/(sha256(k.encode()).hexdigest()[:20]+'.json')
        if dest.exists():
            return read(dest)
        picked=None
        checks=[]
        with scratch() as name:
            work=Path(name)
            copy_source(work)
            for body in packages(tab[k],answers.get(k)):
                install(work,p.SRC,{k:body},meta)
                try:
                    native=p.verify(work,meta[k]['file'],meta[k]['name'],timeout=45)
                except subprocess.TimeoutExpired:
                    native=dict(verified=False,summary='timeout',errors=[])
                checks.append(dict(hash=sha256(body.encode()).hexdigest(),summary=native['summary'],
                                   verified=native['verified'],errors=[x['message'] for x in native['errors'][:2]]))
                if native['verified']:
                    picked=body
                    break
        result=dict(id=k,picked=picked,checks=checks)
        p.rep.dump(dest,result)
        return result
    (out_dir/'cortenmm').mkdir(exist_ok=True)
    jobs=[k for k in sorted(tab) if k not in incoming and packages(tab[k],answers.get(k))]
    with ThreadPoolExecutor(max_workers=4) as pool:
        rows=list(pool.map(solve,jobs))
    additions={r['id']:r['picked'] for r in rows if r['picked']}
    combined={**incoming,**additions}
    result,_=trial('cortenmm',combined,meta)
    if not result['verified']:
        combined=dict(incoming)
        for k,b in sorted(additions.items()):
            attempt={**combined,k:b}
            if trial('cortenmm',attempt,meta)[0]['verified']:
                combined=attempt
        result,_=trial('cortenmm',combined,meta)
    if not result['verified']:
        raise RuntimeError('whole-crate replay failed')
    p.rep.dump(out_dir/'cortenmm-bodies.json',combined)
    out=dict(checked_targets=len(rows),checks=sum(len(r['checks']) for r in rows),incoming=len(incoming),
             independent_new=list(additions),joint_new=sorted(combined.keys()-incoming.keys()),
             count=len(combined),native=result)
    p.rep.dump(out_dir/'cortenmm-result.json',out)
    print('cortenmm',out,flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('action',choices=('prepare','ask','development','holdout','cortenmm'))
    args=parser.parse_args()
    OUT.mkdir(exist_ok=True)
    if args.action=='prepare':
        prepare()
    elif args.action=='ask':
        for cohort in ('development','holdout','cortenmm'):
            ask(cohort)
    elif args.action=='cortenmm':
        p.rep.environment()
        run_crate()
    else:
        run_extracted(args.action)
