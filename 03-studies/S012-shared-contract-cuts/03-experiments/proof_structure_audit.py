"""Paired interventions on already verified development deliveries. No test artifacts are opened."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re

import scoped_run as sc
from witness_index import flat

p=sc.p
RUN=p.STUDY/'04-results/20261120-004'
OUT=RUN/'01-outputs'


def source_body(raw,row):
    cat=sc.Catalog.from_extracted(raw,sc.ext.LIBRARY)
    decl=sc.ext.target_of(cat,row)
    return cat,decl,p.arg(decl.node,'body')


def run(row):
    name=row['task']
    file=Path(row['input'])
    receipt=sc.read(file.parent/'result.json')
    raw=file.read_bytes()
    accepted=(file.parent/receipt['final_candidate']).read_bytes()
    old,target,body=source_body(raw,row)
    cat,final,new=source_body(accepted,row)
    assert (target.name,target.mode)==(final.name,final.mode)
    original=raw.decode()
    def check(data):
        n=sc.ext.verify_one(original,data.decode(),120)
        return {k:n[k] for k in ('accepted','timeout','verifier_accepted','checker_accepted','verification')}
    labels=Counter()
    calls=[]
    for node in p.rep.walk(new):
        if node.type in ('if_expression','let_declaration','assert_expression','choose_expression',
                         'assert_forall_expression','while_expression','for_expression'):
            labels[node.type]+=1
        if node.type!='expression_statement':
            continue
        stmt=next(iter(node.named_children),None)
        if not stmt or stmt.type!='call_expression':
            continue
        fn=p.arg(stmt,'function')
        symbol=flat(p.arg(fn,'field')) if fn.type=='field_expression' else flat(fn).split('::<')[0].split('::')[-1]
        defs=cat.byname.get(symbol,[])
        if defs and all(d.mode=='proof' for d in defs):
            calls.append((node.start_byte,node.end_byte,symbol))
    replaced=bytearray(accepted)
    for lo,hi,_ in reversed(calls):
        replaced[lo:hi]=b'{}'
    projected=raw[:body.start_byte]+new.text+raw[body.end_byte:]
    header=lambda x: re.sub(rb'\s+',b'',p.header(x).encode())
    ret=dict(task=name,group=row['group'],mode=target.mode,structures=dict(labels),
             executable_calls=[v for _,_,v in calls],changed_header=header(target)!=header(final),
             added_proof_decls=sorted({d.key for d in cat.target_by_pos.values() if d.mode=='proof'}
                                    -{d.key for d in old.target_by_pos.values() if d.mode=='proof'}),
             body_only=check(projected), drop_calls=check(replaced) if calls else None)
    # Match the original baseline's full accepted-file replay on every intervened task.
    ret['control']=check(accepted)
    if not ret['control']['accepted']:
        raise RuntimeError('Baseline control failed '+name)
    p.rep.dump(OUT/'diagnosis'/(name+'.json'),ret)
    return ret


if __name__=='__main__':
    rows=[r for r in sc.cohorts()['development'] if (lambda v:v['external'] and not
          (v['model']['accepted'] or v['old']['accepted']))(sc.read(sc.OUT/'development'/(r['task']+'.json')))]
    (OUT/'diagnosis').mkdir(exist_ok=True,parents=True)
    with ThreadPoolExecutor(max_workers=3) as workers:
        records=list(workers.map(run,rows))
    print('controls',len(records),'body only',sum(r['body_only']['accepted'] for r in records),
          'calls',sum(bool(r['executable_calls']) for r in records),'drop loses',
          sum(bool(r['drop_calls'] and not r['drop_calls']['accepted']) for r in records),flush=True)
