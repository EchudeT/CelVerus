"""Rebuild all candidates from a missing-proof input and replay prompt-matched model enumerations."""
from hashlib import sha256
import json
import time

import constructive_space as witnesses
import observer_helpers as helpers
import scoped_run as sc
import substitution_space as relations
import system_transfer_portfolio as legacy


def digest(text):
    return sha256(text.encode()).hexdigest()


def response(bank,method,question):
    if not question:
        return None,0
    item=bank.get(method,{}).get(digest(question))
    if not item:
        return None,0
    return item['response'],item['seconds']


def observer_plans(space,reply):
    if not isinstance(reply,dict) or not isinstance(reply.get('plans'),list):
        return []
    for v in reply['plans'][:2]:
        if not isinstance(v,dict) or not isinstance(v.get('L'),list):
            continue
        ids=[]
        for k in v['L']:
            i=relations.number(k,'L',len(space['rules']))
            if i is None and isinstance(k,str):
                matches=[j for j,d in enumerate(space['rules']) if d['name'].split('::')[-1]==k]
                i=matches[0] if len(matches)==1 else k
            ids.append(i)
        v['L']=ids
    return helpers.decode(space,reply)


def source_search(row,raw,bank,limit):
    start=time.monotonic()
    cat=sc.Catalog.from_extracted(raw,sc.ext.LIBRARY)
    t=sc.ext.target_of(cat,row)
    static=[]
    proposed=[]
    questions=[]
    if t:
        original=sc.p.arg(t.node,'body')
        lo,hi=original.start_byte,original.end_byte
        static.extend(legacy.candidates(row,raw,t,cat))
        obs=helpers.local_spaces(cat,t)
        joined=relations.build(cat,t,obs) if obs else None
        site=witnesses.build(cat,t)
        configs=[('observer',obs,helpers.prompt,helpers.deterministic,observer_plans,helpers.compile_plans),
                 ('substitution',joined,relations.question,relations.static_plans,relations.decode,relations.packages),
                 ('construction',site,witnesses.question,witnesses.static,witnesses.decode,witnesses.packages)]
        for label,space,prompt,default,decode,compile_space in configs:
            if not space:
                continue
            static.extend((label,b) for b in compile_space(space,default(space)))
            q=prompt(space)
            reply,latency=response(bank,label,q)
            if latency or reply:
                questions.append(dict(method=label,hash=digest(q),seconds=latency))
            if reply and reply.get('status')=='completed' and reply.get('returned_model')==sc.ext.MODEL:
                plans=decode(space,relations.payload(reply.get('text') or ''))
                proposed.extend((label,b) for b in compile_space(space,plans))
    delay=sum(z['seconds'] for z in questions)
    result=dict(task=row['task'],group=row['group'],questions=questions,model_seconds=delay,
                static=False,combined=False,checks=[],prepared_seconds=time.monotonic()-start,
                static_space=len({b for _,b in static}),model_space=len({b for _,b in proposed}))
    seen=set()
    full=raw.decode()
    for kind,packets in [('static',static),('model',proposed)]:
        for label,body in packets:
            fingerprint=digest(body)
            if fingerprint in seen:
                continue
            elapsed=time.monotonic()-start
            left=limit-elapsed-(delay if kind=='model' else 0)
            if left<1:
                break
            seen.add(fingerprint)
            candidate=(raw[:lo]+body.encode()+raw[hi:]).decode()
            native=sc.ext.verify_one(full,candidate,min(35,left))
            elapsed=time.monotonic()-start
            result['checks'].append(dict(stage=kind,method=label,sha256=fingerprint,accepted=native['accepted'],
                                         timeout=native['timeout'],seconds=native['seconds']))
            if native['accepted'] and elapsed+(delay if kind=='model' else 0)<=limit:
                result.update(static=kind=='static',combined=elapsed+delay<=limit,stage=kind,
                              method=label,region=[lo,hi],body=body,native=native)
                break
        if result.get('native'):
            break
    result['native_seconds']=time.monotonic()-start
    result['charged_seconds']=result['native_seconds']+delay
    if result.get('native'):
        result['replay']=sc.ext.verify_one(full,candidate,90)
        assert result['replay']['accepted']
    return result


if __name__=='__main__':
    from pathlib import Path
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source',type=Path)
    parser.add_argument('target',help='Original Verus function name')
    parser.add_argument('--bank',type=Path)
    parser.add_argument('--seconds',type=int,default=300)
    a=parser.parse_args()
    bank=sc.read(a.bank) if a.bank else {}
    print(json.dumps(source_search(dict(task=a.target,group='file',benchmark='VeruSAGE-Bench'),
                                   a.source.read_bytes(),bank,a.seconds),ensure_ascii=False,indent=2))
