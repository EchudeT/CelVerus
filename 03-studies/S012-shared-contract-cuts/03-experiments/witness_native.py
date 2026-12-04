"""Verify masked originals in batches, attribute diagnostics, and certify retained patches jointly."""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import path_induction as p
from study_runtime import check

RUN=p.STUDY/'04-results/20261119-009'
OUT=RUN/'01-outputs'


def save(name,value):
    p.rep.dump(OUT/(name+'.json'),value)


def load(name):
    return json.loads((OUT/(name+'.json')).read_text(encoding='utf-8'))


def inventory(repo):
    if repo=='mathspec':
        index=json.loads((p.rep.STUDY/'01-cases/mathspec-tasks.json').read_text(encoding='utf-8'))['tasks']
        assert len(index)==104
        for f,sha in {(t['file'],t['source_sha256']) for t in index}:
            if p.rep.sha((p.rep.SOURCE/f).read_bytes())!=sha:
                raise ValueError('source drift: '+f)
        return index
    frozen,items=p.inventory()
    pos={(i.file,i.name,i.node.start_point.row+1):i for i in items}
    records=[]
    for t in frozen:
        if t['active']:
            it=pos[t['file'],t['name'],t['line']]
            b=p.arg(it.node,'body')
            records.append(dict(**t,id=t['file']+'#'+t['name']+'@'+str(t['line']),body_start=b.start_byte,body_end=b.end_byte))
    assert len(records)==114
    return records


def install(work,base,active,meta):
    by_file=defaultdict(list)
    for key,body in active.items():
        by_file[meta[key]['file']].append((meta[key],body))
    spans=defaultdict(list)
    for f,rows in by_file.items():
        src=(base/f).read_bytes()
        chunks=[]
        cursor=delta=0
        for row,body in sorted(rows,key=lambda r:r[0]['body_start']):
            lo,hi=row['body_start'],row['body_end']
            value=body.encode()
            chunks.extend([src[cursor:lo],value])
            start=row['line']+delta
            end=1+src[:lo].count(b'\n')+delta+value.count(b'\n')
            spans[f].append((start,end,row['id']))
            delta+=value.count(b'\n')-src[lo:hi].count(b'\n')
            cursor=hi
        (work/f).write_bytes(b''.join([*chunks,src[cursor:]]))
    return spans


def verify_math(work):
    proc,sec=check(work,['--multiple-errors','4'])
    errors=[]
    for line in proc.stderr.splitlines():
        if not line.startswith(b'{'):
            continue
        d=json.loads(line)
        if d['level']=='error' and not d['message'].startswith('aborting'):
            errors.append(dict(message=d['message'],spans=[
                (s['file_name'],s['line_start']) for s in d['spans'] if s['is_primary']]))
    summary=proc.stdout.decode(errors='replace').strip()
    return dict(verified=proc.returncode==0 and bool(re.search(r'[1-9]\d* verified, 0 errors',summary)),
                summary=summary,errors=errors,seconds=sec,exit=proc.returncode)


def trial(repo,active,meta,*,corten_verify=None):
    base=p.SRC if repo=='cortenmm' else p.rep.SOURCE
    with tempfile.TemporaryDirectory(dir=p.rep.WORKSPACE/'.cache') as td:
        work=Path(td)
        shutil.copytree(base/'src',work/'src')
        spans=install(work,base,active,meta)
        try:
            result=(corten_verify or p.verify)(work) if repo=='cortenmm' else verify_math(work)
        except subprocess.TimeoutExpired:
            result=dict(verified=False,summary='timeout',errors=[],seconds=None,exit=None)
    identified=defaultdict(list)
    for e in result['errors']:
        keys=set()
        for f,line,*_ in e['spans']:
            f=f.replace('\\','/')
            keys.update(k for lo,hi,k in spans.get(f,()) if lo<=line<=hi)
        if len(keys)==1:
            identified[keys.pop()].append(e['message'])
    return result,identified


def mathspec_passed(result):
    return result['verified'] and '104 verified, 0 errors' in result['summary']


def mathspec_joint(meta, rows):
    winners = {r['id']:r['winners'] for r in rows if r['winners']}
    chosen = {k:options[0] for k,options in winners.items()}

    def verify(edits):
        return trial('mathspec',{k:v['body'] for k,v in edits.items()},meta)[0]

    first = verify(chosen)
    joint = first
    if not mathspec_passed(first):
        chosen = {}
        for k, options in winners.items():
            for proof in options:
                attempt = dict(chosen, **{k:proof})
                if mathspec_passed(verify(attempt)):
                    chosen = attempt
                    break
        joint = verify(chosen)
    if not mathspec_passed(joint):
        raise ValueError('Joint certification failed')
    return dict(first=first,selected=chosen,native=joint)


def certify(repo,stage,active):
    meta={r['id']:r for r in inventory(repo)}
    pending=dict(active)
    failed={}
    history=[]
    def run(group):
        res,ids=trial(repo,group,meta)
        history.append(dict(targets=list(group),summary=res['summary'],seconds=res['seconds'],
                            exit=res['exit'],identified=dict(ids),errors=res['errors'][:3]))
        print(repo,stage,len(group),res['summary'][-70:],len(ids),flush=True)
        return res,ids
    def isolate(group):
        res,ids=run(group)
        if res['verified']:
            return
        if ids:
            failed.update(ids)
            return
        if len(group)==1:
            key=next(iter(group))
            failed[key]=[res['summary'] or 'unattributed native diagnostic',
                         *(e['message'] for e in res['errors'][:2])]
            return
        keys=list(group)
        for half in (keys[:len(keys)//2],keys[len(keys)//2:]):
            isolate({k:group[k] for k in half})
    green=None
    while pending:
        result,ids=run(pending)
        if result['verified']:
            green=result
            break
        if ids:
            failed.update(ids)
        elif len(pending)==1:
            failed[next(iter(pending))]=[result['summary'] or 'unattributed native diagnostic']
        else:
            keys=list(pending)
            for half in (keys[:len(keys)//2],keys[len(keys)//2:]):
                isolate({k:pending[k] for k in half})
            if not any(k in failed for k in pending):
                # The two subgroups pass apart but not together. Establish an
                # actual compatible set and label excluded edits separately.
                accepted={}
                for k,b in pending.items():
                    res,_=run(dict(accepted,**{k:b}))
                    if res['verified']:
                        accepted[k]=b
                    else:
                        failed[k]=['incompatible joint selection']
        pending={k:b for k,b in pending.items() if k not in failed}
    record=dict(stage=stage,passed=list(pending),failures=failed,green=green,trials=history)
    save(repo+'-'+stage,record)
    return record


def baseline(repo):
    rows=inventory(repo)
    orig,_=trial(repo,{}, {})
    if not orig['verified']:
        raise RuntimeError(repo+' original: '+orig['summary'])
    save(repo+'-original',orig)
    return certify(repo,'empty',{r['id']:'{}' for r in rows})


if __name__=='__main__':
    p.rep.environment()
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(baseline,sys.argv[1:] or ('mathspec','cortenmm')))
