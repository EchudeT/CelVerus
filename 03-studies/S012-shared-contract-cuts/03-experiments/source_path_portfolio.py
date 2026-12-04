"""Run the paired portfolio on one missing-proof source with optional exact-prompt model responses."""
import argparse
import json
from pathlib import Path
import time

import quantifier_paths as graph
import source_portfolio as source
from substitution_space import payload


def search(row, raw, bank, limit):
    first=source.source_search(row,raw,bank,limit)
    if first['combined'] or first['charged_seconds']>=limit:
        return first
    start=time.monotonic()
    charged=first['charged_seconds']
    def elapsed():
        return charged + time.monotonic()-start
    cat=source.sc.Catalog.from_extracted(raw,source.sc.ext.LIBRARY)
    target=source.sc.ext.target_of(cat,row)
    space=graph.build(cat,target)
    first['path_checks']=[]
    if space:
        lo,hi=space['region']
        question=graph.question(space)
        seen=set()
        for stage in ['path-static','path-model']:
            plans=[(0,'')]
            if stage=='path-model':
                seen={r['sha256'] for r in first['path_checks'] if not r['timeout']}
                answer,delay=source.response(bank,'quantifier-paths',question)
                charged+=delay
                if answer or delay:
                    first['questions'].append(dict(method='quantifier-paths',hash=source.digest(question),seconds=delay))
                    first['model_seconds']+=delay
                if not answer or answer['status']!='completed' or answer['returned_model']!=source.sc.ext.MODEL:
                    break
                plans=graph.decode(space,payload(answer['text']))
            for body in graph.packages(space,plans):
                left=limit-elapsed()
                if left<1:
                    break
                h=source.digest(body)
                if h in seen:
                    continue
                seen.add(h)
                patch=(raw[:lo]+body.encode()+raw[hi:]).decode()
                v=source.sc.ext.verify_one(raw.decode(),patch,min(35,left))
                first['path_checks'].append(dict(stage=stage,sha256=h,accepted=v['accepted'],
                                                 timeout=v['timeout'],seconds=v['seconds']))
                if v['accepted'] and elapsed()<=limit:
                    first['native_seconds']+=time.monotonic()-start
                    first.update(combined=True,static=stage=='path-static',stage=stage,method='quantifier-paths',region=[lo,hi],
                                 body=body,native=v,charged_seconds=elapsed())
                    first['replay']=source.sc.ext.verify_one(raw.decode(),patch,90)
                    assert first['replay']['accepted']
                    return first
    first['native_seconds']+=time.monotonic()-start
    first['charged_seconds']=elapsed()
    return first


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('source',type=Path)
    ap.add_argument('target')
    ap.add_argument('--bank',type=Path)
    ap.add_argument('--seconds',type=int,default=300)
    args=ap.parse_args()
    bank=source.sc.read(args.bank) if args.bank else {}
    result=search(dict(task=args.target,group='file',benchmark='VeruSAGE-Bench'),args.source.read_bytes(),bank,args.seconds)
    print(json.dumps(result,ensure_ascii=False,indent=2))
