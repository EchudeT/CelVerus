"""Frozen paired evaluation of model-enumerated observation and induction spaces."""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
from pathlib import Path
import argparse
import json
import re
import subprocess
import sys
import time

import cut_site_trial as cut
import interface_trial as prior
import observer_helpers as h
import scoped_run as sc
import system_transfer_portfolio as portfolio

RUN = sc.p.STUDY/'04-results/20261120-007'
OUT = RUN/'01-outputs'
read = sc.read
dump = sc.p.rep.dump
GROUPS = ('development','new','cortenmm')


def frozen_cohort():
    base = sc.ext.ROOT/'03-studies/S004-obligation-bridge-repair'
    sys.path.insert(0,str(base/'03-experiments'))
    import prepare_verusage as data
    env=read(base/'04-results/20261115-071/environment.json')
    seen={r['task'] for rows in prior.cohorts().values() for r in rows}
    seen.update(r['task'] for r in read(cut.RUN/'cohorts.json')['new'])
    def family(k):
        return set(re.findall('[a-z]+',k.split('__')[-1].lower()))-{'lemma','proof','impl','is','the','spec'}
    families=[family(k) for k in seen]
    seen_modules={data.reference_path(k).parent for k in seen}
    candidates=defaultdict(list)
    for row in env:
        k=row['task']
        if not row['eligible'] or k in seen or row['project']=='MA':
            continue
        f=family(k)
        similarity=max((len(f&v)/len(f|v) for v in families if f|v),default=0)
        if similarity>=.65:
            continue
        new_module=data.reference_path(k).parent not in seen_modules
        path=data.UPSTREAM/'tasks'/(k+'.rs')
        candidates[row['project']].append((not new_module,sha256(('observer-transfer-v1/'+k).encode()).hexdigest(),
            dict(task=k,benchmark='VeruSAGE-Bench',group=row['project'],input=path.relative_to(sc.ext.ROOT).as_posix(),
                 sha256=sha256(path.read_bytes()).hexdigest(),new_module=new_module,max_name_jaccard=similarity)))
    picked=[]
    for choices in candidates.values():
        count=0
        for _,_,row in sorted(choices):
            f=family(row['task'])
            if any(f==family(x['task']) for x in picked):
                continue
            picked.append(row)
            count+=1
            if count==6:
                break
    dump(RUN/'new.json',picked)


def rows(group):
    return sc.cohorts()['development'] if group=='development' else read(RUN/'new.json')


def incoming_dev(row):
    r=read(prior.OUT/'development'/(row['task']+'.json'))
    return bool(r['old'] or r['model']['budgeted_addition']),r['source_seconds']+r['model']['elapsed']


def pack(cat,t,repository=False):
    start=time.monotonic()
    s=h.local_spaces(cat,t,repository)
    if s:
        s['question']=h.prompt(s)
        s['prepare_seconds']=time.monotonic()-start
    return s


def schedule(group,table,eligible):
    by=defaultdict(list)
    for k,s in table.items():
        if k not in eligible or not s or not s['question']:
            continue
        choices=sum(len(o['axes']) for o in s['scopes'])
        if choices==1 and len(s['rules'])<2:
            continue
        source=k.split('__')[0] if group!='cortenmm' else k.split('#')[0]
        by[source].append((-int(any('actuals' in o for o in s['scopes'])),-min(4,choices),
                           -min(4,len(s['rules'])),sha256(k.encode()).hexdigest(),k))
    ordered=[sorted(by[g]) for g in sorted(by)]
    keys=[order[i][-1] for i in range(max(map(len,ordered),default=0)) for order in ordered if i<len(order)]
    return keys[:{'development':42,'new':12,'cortenmm':8}[group]]


def prepare(group):
    start=time.monotonic()
    if group=='cortenmm':
        baseline={**read(prior.REV_BASE),**read(prior.OUT/'cortenmm-additions.json')}
        with sc.masked_project():
            cat=sc.Catalog('cortenmm')
            table={m['id']:pack(cat,cat.target_by_pos[m['file'],m['line'],m['name']],True) for m in cat.tasks}
        eligible=sorted((k for k,s in table.items() if s and k not in baseline),
                        key=lambda k:(-len(table[k]['scopes']),-len(table[k]['rules']),sha256(k.encode()).hexdigest()))[:18]
    else:
        table={}
        eligible=[]
        for row in rows(group):
            raw=sc.source(row,'development' if group=='development' else 'holdout')
            tick=time.monotonic()
            cat=sc.Catalog.from_extracted(raw,sc.ext.LIBRARY)
            t=sc.ext.target_of(cat,row)
            s=pack(cat,t)
            if s:
                s['prepare_seconds']=time.monotonic()-tick
            table[row['task']]=s
            if group!='development' or not incoming_dev(row)[0]:
                eligible.append(row['task'])
    chosen=schedule(group,table,set(eligible))
    dump(OUT/(group+'-spaces.json'),table)
    dump(OUT/(group+'-allocation.json'),dict(jobs=eligible,questions=chosen,wall_seconds=time.monotonic()-start))
    print(group,'all',len(table),'spaces',sum(bool(s) for s in table.values()),'questions',len(chosen),flush=True)


def ask(group):
    folder=OUT/(group+'-answers')
    folder.mkdir(exist_ok=True)
    table=read(OUT/(group+'-spaces.json'))
    keys=read(OUT/(group+'-allocation.json'))['questions']
    def query(k):
        dest=folder/(sha256(k.encode()).hexdigest()[:24]+'.json')
        if dest.exists():
            return read(dest)
        tick=time.monotonic()
        record=dict(task=k,plans=[])
        try:
            response=sc.ext.pivot_search.api.call(sc.ext.MODEL,[dict(role='user',content=table[k]['question'])],3200,'low',105)
            record['response']={q:response.get(q) for q in ('status','returned_model','text','usage','incomplete_details')}
            if response['status']=='completed' and response['returned_model']==sc.ext.MODEL:
                text=re.sub(r'^' + chr(96)*3 + r'(?:json)?\s*|\s*' + chr(96)*3 + r'$','',response['text'].strip(),flags=re.I)
                try:
                    record['plans']=h.decode(table[k],json.loads(text))
                except ValueError:
                    pass
            record['status']='valid' if record['plans'] else 'no_valid_plan'
        except Exception as exc:
            record.update(status='service',reason=type(exc).__name__)
        record['seconds']=time.monotonic()-tick
        dump(dest,record)
        return record
    with ThreadPoolExecutor(max_workers=2) as pool:
        for k,result in zip(keys,pool.map(query,keys)):
            print('model',group,k,result['status'],flush=True)


def answer(group,key):
    dest=OUT/(group+'-answers')/(sha256(key.encode()).hexdigest()[:24]+'.json')
    return read(dest) if dest.exists() else dict(plans=[],seconds=0)


def native_extracted(group):
    table=read(OUT/(group+'-spaces.json'))
    folder=OUT/group
    folder.mkdir(exist_ok=True)
    def run(row):
        k=row['task']
        dest=folder/(k+'.json')
        if dest.exists():
            return read(dest)
        raw=sc.source(row,'development' if group=='development' else 'holdout')
        full=raw.decode()
        limit=1200 if group=='development' else 300
        s=table[k]
        elapsed=(s or {}).get('prepare_seconds',0)
        rec=dict(task=k,group=row['group'],previous=False,static=False,model=False,checks=[])
        if group=='development':
            known,cost=incoming_dev(row)
            elapsed+=cost
            rec['previous']=known
        else:
            start=time.monotonic()
            cat=sc.Catalog.from_extracted(raw,sc.ext.LIBRARY)
            t=sc.ext.target_of(cat,row)
            if t:
                b=sc.p.arg(t.node,'body')
                seen=set()
                for label,body in portfolio.candidates(row,raw,t,cat):
                    left=limit-(time.monotonic()-start)
                    if left<=1:
                        break
                    if body in seen:
                        continue
                    seen.add(body)
                    result=sc.ext.verify_one(full,(raw[:b.start_byte]+body.encode()+raw[b.end_byte:]).decode(),min(35,left))
                    rec['checks'].append(dict(stage='previous',kind=label,**result))
                    if result['accepted'] and time.monotonic()-start<=limit:
                        rec.update(previous=True,body=body,region=[b.start_byte,b.end_byte])
                        break
            elapsed+=time.monotonic()-start
        rec['prior_seconds']=elapsed
        reply=answer(group,k)
        rec['model_seconds']=reply['seconds']
        if not rec['previous'] and s:
            lo,hi=s['region']
            rec['region']=[lo,hi]
            seen=set()
            for stage,plans in [('static',h.deterministic(s)),('model',reply['plans'])]:
                if stage=='model':
                    elapsed+=reply['seconds']
                tick=time.monotonic()
                candidates=h.compile_plans(s,plans)
                elapsed+=time.monotonic()-tick
                for body in candidates:
                    if body in seen:
                        continue
                    left=limit-elapsed
                    if left<=1:
                        break
                    seen.add(body)
                    tick=time.monotonic()
                    result=sc.ext.verify_one(full,(raw[:lo]+body.encode()+raw[hi:]).decode(),min(35,left))
                    elapsed+=time.monotonic()-tick
                    rec['checks'].append(dict(stage=stage,sha256=sha256(body.encode()).hexdigest(),**result))
                    if result['accepted'] and elapsed<=limit:
                        rec.update(body=body,stage=stage)
                        rec[stage]=True
                        break
                if rec[stage]:
                    break
        if 'body' in rec:
            lo,hi=rec['region']
            rec['replay']=sc.ext.verify_one(full,(raw[:lo]+rec['body'].encode()+raw[hi:]).decode(),90)
            assert rec['replay']['accepted']
        rec['seconds']=elapsed
        # Questions are scheduled proactively. Charge the reply even on an accepted static result.
        rec['within_budget']=bool(rec['model'] or
            ((rec['previous'] or rec['static']) and elapsed+reply['seconds']<=limit))
        if group=='development' and rec['previous']:
            rec['within_budget']=True  # The incoming certificate is served before the new branch.
        dump(dest,rec)
        return rec
    with ThreadPoolExecutor(max_workers=3) as pool:
        rs=list(pool.map(run,rows(group)))
    print(group,len(rs),sum(r['within_budget'] for r in rs),flush=True)


def repository():
    sc.p.rep.environment()
    group='cortenmm'
    folder=OUT/group
    folder.mkdir(exist_ok=True)
    table=read(OUT/(group+'-spaces.json'))
    chosen=read(OUT/(group+'-allocation.json'))['jobs']
    meta={m['id']:m for m in sc.inventory('cortenmm')}
    baseline={**read(prior.REV_BASE),**read(prior.OUT/'cortenmm-additions.json')}
    def test(k):
        dest=folder/(sha256(k.encode()).hexdigest()[:24]+'.json')
        if dest.exists():
            return read(dest)
        s=table[k]
        rec=dict(task=k,checks=[],body=None)
        seen=set()
        with sc.scratch() as temp:
            work=Path(temp)
            sc.copy_source(work)
            for stage,plans in [('static',h.deterministic(s)),('model',answer(group,k)['plans'])]:
                # Repository allocation per target: first and last two distinct compilations of each stage.
                bodies=h.compile_plans(s,plans)
                for body in dict.fromkeys(bodies[:2]+bodies[-2:]):
                    if body in seen:
                        continue
                    seen.add(body)
                    sc.install(work,sc.p.SRC,{k:body},meta)
                    try:
                        outcome=sc.p.verify(work,meta[k]['file'],meta[k]['name'],timeout=45)
                    except subprocess.TimeoutExpired:
                        outcome=dict(verified=False,summary='timeout')
                    rec['checks'].append(dict(stage=stage,verified=outcome['verified'],summary=outcome['summary']))
                    if outcome['verified']:
                        rec.update(body=body,stage=stage)
                        break
                if rec['body']:
                    break
        dump(dest,rec)
        return rec
    with ThreadPoolExecutor(max_workers=3) as pool:
        results=list(pool.map(test,chosen))
    winners={x['task']:x['body'] for x in results if x['body']}
    native,_=sc.trial(group,{**baseline,**winners},meta)
    if not native['verified']:
        keep={}
        for k,b in sorted(winners.items()):
            if sc.trial(group,{**baseline,**keep,k:b},meta)[0]['verified']:
                keep[k]=b
        winners=keep
    replay,_=sc.trial(group,{**baseline,**winners},meta)
    assert replay['verified']
    dump(OUT/'cortenmm-additions.json',winners)
    dump(OUT/'cortenmm-joint.json',dict(prior=len(baseline),jobs=len(chosen),accepted=list(winners),replay=replay))
    print(group,len(baseline)+len(winners),replay['summary'],flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('phase',choices=('cohort','prepare','ask','verify'))
    parser.add_argument('group',choices=GROUPS,nargs='?')
    a=parser.parse_args()
    if a.phase=='cohort':
        frozen_cohort()
    elif a.phase=='prepare':
        prepare(a.group)
    elif a.phase=='ask':
        ask(a.group)
    elif a.group=='cortenmm':
        repository()
    else:
        native_extracted(a.group)
