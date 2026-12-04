"""Prove a single file from source, replaying only exact-question model responses."""
import argparse
from pathlib import Path
import json
import time

import focused_trial as trial
import source_path_portfolio as prior
from substitution_space import payload


def search(row,raw,bank,limit):
    result=prior.search(row,raw,bank,limit)
    previous=result['charged_seconds']
    if result['combined'] or previous>=limit:
        return result
    start=time.monotonic()
    cat=trial.sc.Catalog.from_extracted(raw,trial.sc.ext.LIBRARY)
    space=trial.focus.build(cat,trial.sc.ext.target_of(cat,row))
    if space is None:
        result['charged_seconds']+=time.monotonic()-start
        return result
    question=trial.focus.question(space)
    response,delay=prior.source.response(bank,'focused',question)
    plans=[]
    if response and response.get('status')=='completed' and response.get('returned_model')==trial.sc.ext.MODEL:
        plans=trial.focus.decode(space,payload(response.get('text','')))
    space['prepare_seconds']=time.monotonic()-start
    rec=trial.run_space(raw,space,dict(plans=plans,seconds=delay),limit,previous)
    result['charged_seconds']=rec['charged']
    result['focused_checks']=rec['checks']
    if rec['stage']:
        result.update(combined=True,static=rec['stage']=='static',stage='focused-'+rec['stage'],
                      method='focused',body=rec['body'],region=space['region'],replay=rec['replay'])
    return result


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('source',type=Path)
    ap.add_argument('target')
    ap.add_argument('--seconds',type=int,default=300)
    ap.add_argument('--bank',type=Path)
    a=ap.parse_args()
    result=search(dict(task=a.target,group='file',benchmark='VeruSAGE-Bench'),a.source.read_bytes(),
                  trial.read(a.bank) if a.bank else {},a.seconds)
    print(json.dumps(result,ensure_ascii=False,indent=2))
