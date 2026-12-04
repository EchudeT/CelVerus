"""One small model proposal per uninspected task, with the previous static search as a paired control."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import time

import interface_trial as prev
import scoped_run as sc
from local_cut_search import actions,packages,sketch
from quantified_interfaces import compile_space

RUN=sc.p.STUDY/'04-results/20261120-005'
OUT=RUN/'01-outputs'
read=sc.read
BUDGET=300


def source(row,group):
    return sc.source(row,'development' if group=='paired' else 'holdout')


def prepare():
    for group,rows in read(RUN/'cohorts.json').items():
        table={}
        for row in rows:
            tick=time.monotonic()
            raw=source(row,group)
            cat=sc.Catalog.from_extracted(raw,sc.ext.LIBRARY)
            t=sc.ext.target_of(cat,row)
            static=compile_space(cat,t)
            common_time=time.monotonic()-tick
            start=time.monotonic()
            card=sketch(cat,t)
            b=sc.p.arg(t.node,'body') if t else None
            table[row['task']]=dict(static=prev.plans(static,None),card=card,mode=t.mode if t else None,
                region=[b.start_byte,b.end_byte] if b else None,static_seconds=common_time,card_seconds=time.monotonic()-start)
        sc.p.rep.dump(OUT/(group+'-spaces.json'),table)
        print(group,len(rows),'cards',sum(bool(v['card']) for v in table.values()),flush=True)


def query(card):
    start=time.monotonic()
    record={}
    try:
        reply=sc.ext.pivot_search.api.call(sc.ext.MODEL,[dict(role='user',content=card['prompt'])],2500,'low',95)
        record['reply']=reply
        if reply['status']=='completed' and reply['returned_model']==sc.ext.MODEL:
            text=reply['text'].strip()
            if text.startswith('\x60\x60\x60') and text.endswith('\x60\x60\x60'):
                text=text.split('\n',1)[-1].rsplit('\x60\x60\x60',1)[0].strip()
            try:
                payload=json.loads(text)
            except ValueError:
                payload=None
            record['actions']=actions(card,payload)
        record['status']='valid' if record.get('actions') else 'no_actions'
    except Exception as exc:
        record.update(status='unavailable',error=type(exc).__name__)
    record['seconds']=round(time.monotonic()-start,3)
    return record


def run(group):
    rows=read(RUN/'cohorts.json')[group]
    table=read(OUT/(group+'-spaces.json'))
    folder=OUT/group
    folder.mkdir(exist_ok=True)
    answers_path=OUT/(group+'-answers.json')
    answers=read(answers_path) if answers_path.exists() else {}
    # Calls are allocated entirely from the input. No verification feedback is used.
    for row in rows:
        k=row['task']
        card=table[k]['card']
        if card and k not in answers:
            answers[k]=query(card)
            sc.p.rep.dump(answers_path,answers)
    def solve(row):
        k=row['task']
        dest=folder/(k+'.json')
        if dest.exists():
            return read(dest)
        raw=source(row,group)
        space=table[k]
        ans=answers.get(k,{})
        card=space['card']
        candidates=packages(card,ans.get('actions',[])) if card else []
        record=dict(task=k,group=row['group'],added_candidates=len(candidates),status=ans.get('status'),checks=[],
                    baseline=False,combined=False,body=None,region=space['region'])
        original=raw.decode()
        record['input']=sc.ext.verify_one(original,original,60)
        if record['input']['verifier_accepted']:
            raise RuntimeError('Initially valid task '+k)
        if not space['region']:
            sc.p.rep.dump(dest,record)
            return record
        lo,hi=space['region']
        body=raw[lo:hi].decode()
        schedule=list(dict.fromkeys(space['static']+candidates))
        elapsed=space['static_seconds']
        proposal_seconds=space['card_seconds']+ans.get('seconds',0)
        for b in schedule:
            base=b in space['static']
            left=BUDGET-elapsed-(0 if base else proposal_seconds)
            if left<1:
                break
            tick=time.monotonic()
            inside=b[1:-1] if space['mode']=='proof' else 'proof '+b
            new='{\n'+inside+'\n'+body[1:]
            native=sc.ext.verify_one(original,(raw[:lo]+new.encode()+raw[hi:]).decode(),min(35,left))
            elapsed+=time.monotonic()-tick
            record['checks'].append(dict(stage='static' if base else 'local',**native))
            if native['accepted']:
                record['baseline']=base and elapsed<=BUDGET
                record['combined']=elapsed+proposal_seconds<=BUDGET
                record['body']=new
                break
        record.update(native_pipeline_seconds=elapsed,proposal_seconds=proposal_seconds)
        if record['combined'] or record['baseline']:
            record['replay']=sc.ext.verify_one(original,(raw[:lo]+record['body'].encode()+raw[hi:]).decode(),90)
            assert record['replay']['accepted']
        sc.p.rep.dump(dest,record)
        return record
    with ThreadPoolExecutor(max_workers=3) as workers:
        scored=list(workers.map(solve,rows))
    print(group,len(scored),sum(r['baseline'] for r in scored),sum(r['combined'] for r in scored),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('mode',choices=('prepare','paired','panel','new'))
    mode=parser.parse_args().mode
    if mode=='prepare':
        prepare()
    else:
        run(mode)
