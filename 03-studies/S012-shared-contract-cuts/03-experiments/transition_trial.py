"""Budgeted search over transport relations with one optional two-ID decision per frame."""
import argparse
import time

import recurrence_trial as before
import transition_relations as method

p=before.parent
OUT=before.sc.p.STUDY/'04-results/20261120-020/01-outputs'


def solve(graph,check,obtain,limit,charged,max_checks):
    tick=time.monotonic()
    receipts=[];questions=[];seen=set()
    def left():
        return limit-charged-(time.monotonic()-tick)
    def result(stage=None,body=None):
        return dict(stage=stage,body=body,checks=receipts,questions=questions,eligible=True,
                    charged=limit-left(),region=graph['space']['region'])
    def explore(choices,stage):
        for body in before.interleave([method.bodies(graph,frame,ids) for frame,ids in choices]):
            h=p.digest(body)
            if h in seen:continue
            if left()<1 or len(receipts)>=max_checks:break
            seen.add(h)
            v=check(body,min(22,left()))
            ok=v['accepted'] and left()>=0
            receipts.append(dict(method=stage,hash=h,accepted=ok,seconds=v['seconds'],timeout=v['timeout']))
            if ok:return result(stage,body)
    frames=graph['frames']
    # A single applicable relation has no decision for a model to make.
    easy=[(fr,(0,)) for fr in frames if len(fr['facts'])==1]
    won=explore(easy,'static')
    if won:return won
    choices=[];asked={}
    for frame in frames:
        q=frame['question']
        if not q or left()<5:continue
        if q not in asked:
            if not obtain or len(asked)>=2:continue
            start=time.monotonic()
            r=obtain(q,left())
            asked[q]=r
            if r:
                assert r['question']==q
                charged+=max(0,r['seconds']-(time.monotonic()-start))
                questions.append(dict(hash=p.digest(q),status=r['status'],seconds=r['seconds']))
        r=asked[q]
        if r:
            choices.extend((frame,ids) for ids in method.selections(frame,r.get('plans')))
    won=explore(choices,'model')
    if won:return won
    options=[[(fr,ids) for ids in method.all_ids(fr)] for fr in frames]
    return explore(before.interleave(options),'enumerated') or result()


def native(row,raw,obtain,limit,charged):
    return before.native_file(row,raw,obtain,limit,charged,method.prepare,solve)


def extension(row,raw,rec,answers,limit):
    if rec['combined'] or rec['charged_seconds']>=limit:return rec
    r=native(row,raw,lambda q,_:answers.get(p.digest(q)),limit,rec['charged_seconds'])
    rec['charged_seconds']=r['charged']
    if r['stage']:
        rec.update(combined=True,stage='transport-'+r['stage'],body=r['body'],region=r['region'],replay=r['replay'])
    return rec


def evaluate(group):
    before.evaluate(group,before.OUT,OUT,native,extension)


def repository():
    before.repository(OUT,before.OUT/'cortenmm-additions.json',method.prepare,solve)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('group',choices=('all','development','new','cortenmm'))
    args=parser.parse_args()
    if args.group=='all':
        for g in ('development','new'):evaluate(g)
        repository()
    elif args.group=='cortenmm':repository()
    else:evaluate(args.group)
