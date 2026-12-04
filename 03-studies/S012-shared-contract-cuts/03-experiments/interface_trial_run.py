"""Paired verification of a frozen continuation compiler at the original source entry point."""
from concurrent.futures import ThreadPoolExecutor
from collections import OrderedDict
from itertools import zip_longest
import argparse
import re
import time

import interface_certificates as method
import producer_bindings as producers
import relational_trial as prior
from local_cut_search import expr

t,sc,read,dump,digest=prior.t,prior.sc,prior.read,prior.dump,prior.digest
RUN=sc.p.STUDY/'04-results/20261120-022'
OUT=RUN/'01-outputs'


def streams(cat,d,raw):
    g=method.prepare(cat,d,raw)
    if not g:return None
    space,flat=g
    families=OrderedDict()
    for label,body in flat.items():
        name=label.split(' #')[0]
        # A slot choice retains both orders of the returned witnesses and both premise modes.
        if 'witness' in name or 'scalar result' in name:
            calls=re.findall(r'(?<![.\w])([a-zA-Z_]\w*\([^;\n]*\))(?=;|\n\})',body)
            actual=next((v for v in calls if v.split('(')[0] in cat.byname and v.split('(')[0] not in ('assert','choose')),None)
            if actual:name+=': '+actual[:220]
        families.setdefault(name,[]).append(body)
    for item in producers.relation_graph(cat,d,space):
        families['introduce '+item['description']]=item['bodies']
    return space,families


def native(row,raw,limit,charged,obtain,rank_fallback=None):
    tick=time.monotonic();checked=[];questions=[];seen=set()
    def left():return limit-charged-(time.monotonic()-tick)
    cat=sc.Catalog.from_extracted(raw,sc.ext.LIBRARY);d=sc.ext.target_of(cat,row)
    result=streams(cat,d,raw)
    families=result[1] if result else {}
    def record(stage=None,body=None,replay=None):
        return dict(stage=stage,body=body,region=result[0]['region'] if result else None,eligible=bool(families),
                    checks=checked,questions=questions,charged=limit-left(),replay=replay,families=len(families))
    if not families:return record()
    def search(names,stage,cap,ordered=None):
        batches=zip_longest(*(families[n] for n in names)) if ordered is None else ((b,) for b in ordered)
        for batch in batches:
            for body in batch:
                if len(checked)>=cap or left()<1:return None
                if not body or body in seen:continue
                seen.add(body);modified=method.f.source(raw,result[0],body)
                v=sc.ext.verify_one(raw.decode(),modified,min(18,left()))
                ok=v['accepted'] and left()>=0
                checked.append(dict(stage=stage,accepted=ok,hash=digest(body),seconds=v['seconds'],timeout=v['timeout']))
                if ok:
                    success=record(stage,body)
                    success['replay']=sc.ext.verify_one(raw.decode(),modified,90)
                    assert success['replay']['accepted']
                    return success
    keys=list(families)
    if len(keys)>1 and obtain and left()>5:
        # Preserve whole options and the complete selected goal.
        target=next((method.fs.text(n) for n in method.f.clauses(d,'ensures')),'')
        lines=['Select up to two compatible derivation families for this local obligation. Return {"pick":[0,1]}.',
               'Goal '+target,'In scope '+', '.join(k+':'+v for k,v in result[0]['params'].items())]
        labels=[]
        for name in keys:
            line=str(len(labels))+' '+name
            if len('\n'.join(lines))+len(line)>1550 or len(labels)>=10:break
            lines.append(line);labels.append(name)
        if len(labels)>1:
            q='\n'.join(lines);start=time.monotonic();response=obtain(q,left())
            if response:
                assert response['question']==q
                charged+=max(0,response['seconds']-(time.monotonic()-start))
                payload=response.get('plans')
                ids=payload.get('pick',[]) if isinstance(payload,dict) else []
                selected=list(dict.fromkeys(labels[i] for i in ids[:2] if type(i) is int and 0<=i<len(labels))) if isinstance(ids,list) else []
                questions.append(dict(hash=digest(q),seconds=response['seconds'],status=response['status'],kept=selected))
                if selected:
                    v=search(selected,'model',5)
                    if v:return v
    ordered=None
    if rank_fallback and d.result and left()>=1:
        options=list(dict.fromkeys(body for group in zip_longest(*families.values()) for body in group if body))
        if len(options)>1:
            ordered=rank_fallback(cat,d,result[0],options)
    return search(keys,'enumerated',23,ordered) or record()


def cold(row,raw,bank,answers,current,limit,rank_fallback=None):
    old=prior.source_search(row,raw,bank,answers,limit)
    if old['combined'] or old['charged_seconds']>=limit:return old
    v=native(row,raw,limit,old['charged_seconds'],lambda q,_:current.get(digest(q)),rank_fallback)
    old['charged_seconds']=v['charged']
    if v['stage']:old.update(combined=True,body=v['body'],region=v['region'],stage='interface-'+v['stage'],replay=v['replay'])
    return old


def development():
    group='development';limit=1200;rows=t.old.base.old.rows(group)
    folder=OUT/group;folder.mkdir(parents=True,exist_ok=True)
    wins={v['task']:v['ours'] for v in read(prior.OUT/(group+'-full-replays.json'))}
    obtain=prior.r.parent.prompt_service(group,OUT)
    def one(row):
        k=row['task'];p=folder/(k+'.json')
        if p.exists():return read(p)
        old=read(prior.OUT/group/p.name);won=wins.get(k,old['ours'])
        if won or old['charged']>=limit:
            v=dict(stage='prior' if won else None,eligible=False,charged=old['charged'],checks=[],questions=[])
        else:v=native(row,sc.source(row,group),limit,old['charged'],obtain)
        v.update(task=k,ours=bool(v['stage']),external=old['external'],group=row['group'],service=old['service'])
        dump(p,v);return v
    with ThreadPoolExecutor(max_workers=3) as pool:records=list(pool.map(one,rows))
    by_task={v['task']:v for v in rows}
    bank=read(t.parent.OUT/(group+'-bank.json'))
    answers=[prior.r.answers(root/(group+'-answers')) for root in (prior.r.parent.OUT,prior.r.OUT,prior.prior.OUT,prior.OUT)]
    current=prior.r.answers(OUT/(group+'-answers'))
    audit_folder=OUT/'replays';audit_folder.mkdir(exist_ok=True)
    def replay(v):
        p=audit_folder/(v['task']+'.json')
        if p.exists():return read(p)
        row=by_task[v['task']];raw=sc.source(row,group)
        w=cold(row,raw,bank,answers,current,limit)
        z=cold(row,raw,{},[{}]*4,{},limit)
        r=dict(task=row['task'],ours=w['combined'],stage=w.get('stage'),charged=w['charged_seconds'],native=w.get('replay'),
               match=w.get('body')==v['body'],empty_bank=z['combined'])
        dump(p,r);return r
    with ThreadPoolExecutor(max_workers=3) as pool:audit=list(pool.map(replay,[v for v in records if v['stage'] not in ('prior',None)]))
    dump(OUT/'development-full-replays.json',audit)
    actual={v['task'] for v in records if v['stage']=='prior'}
    assert len(actual)==81 and set(by_task)=={v['task'] for v in records}
    for v in audit:
        if v['ours']:
            assert v['native']['accepted'] and v['charged']<=limit
            actual.add(v['task'])
    baseline={v['task'] for v in records if v['external']}
    byproj={}
    for g in sorted({r['group'] for r in rows}):
        keys={v['task'] for v in rows if v['group']==g}
        byproj[g]=dict(total=len(keys),ours=len(keys&actual),baseline=len(keys&baseline))
    paired=dict(n=len(records),ours=len(actual),baseline=len(baseline),both=len(actual&baseline),
                ours_only=sorted(actual-baseline),baseline_only=sorted(baseline-actual),neither=sorted(set(by_task)-actual-baseline),
                projects=byproj,new=[v['task'] for v in audit if v['ours']])
    dump(OUT/'paired.json',paired)
    print('confirmed',paired['ours'],'vs',paired['baseline'],flush=True)


if __name__=='__main__':
    development()
