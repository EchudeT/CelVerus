"""Type-check grounded calls, screen proof packages, and certify original names together."""
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import csv
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import path_induction as p
from system_contracts import OUT, RUN
from witness_index import Catalog
from witness_native import install, trial

OLD = p.STUDY/'04-results/20261119-009/01-outputs'


def load(file):
    return json.loads(file.read_text(encoding='utf-8'))


def proof(calls):
    return '{\n'+'\n'.join(c['line'] for c in calls)+'\n}'


def scratch():
    return tempfile.TemporaryDirectory(dir=p.rep.WORKSPACE/'.cache')


def copy_source(work):
    shutil.copytree(p.SRC/'src',work/'src')


def type_check(work, timeout=120):
    lib=p.VOSTD/'target'
    cmd=[p.EXE,'--crate-name','lock_protocol_rcu','--crate-type','lib','--edition=2021',
         '--no-verify','--error-format=json','--import',f'vstd_extra={lib}/vstd_extra.verusdata',
         '--extern',f'vstd_extra={lib}/libvstd_extra.rlib','src/lib.rs']
    result=subprocess.run(cmd,cwd=work,env=dict(os.environ,RUSTUP_TOOLCHAIN='1.91.0'),
                          capture_output=True,timeout=timeout)
    errors=[]
    for line in result.stderr.splitlines():
        if line.startswith(b'{'):
            diag=json.loads(line)
            if diag['level']=='error' and not diag['message'].startswith('aborting'):
                errors.append((diag['message'],[(s['file_name'].replace('\\','/'),s['line_start'])
                                                for s in diag['spans'] if s['is_primary']]))
    return result.returncode,errors


def filter_types(calls,meta,*,audit_path=None):
    eligible={k:list(v) for k,v in calls.items()}
    rejected=[]
    with scratch() as td:
        work=Path(td)
        copy_source(work)
        while True:
            spans=install(work,p.SRC,{k:proof(v) for k,v in eligible.items()},meta)
            lines={}
            for f,groups in spans.items():
                for _,end,k in groups:
                    for i in range(len(eligible[k])):
                        lines[f,end-len(eligible[k])+i]=k,i
            code,errors=type_check(work)
            if not code:
                break
            invalid=defaultdict(set)
            for message,locations in errors:
                for loc in locations:
                    if loc in lines:
                        k,i=lines[loc]
                        if i not in invalid[k]:
                            invalid[k].add(i)
                            rejected.append(dict(id=k,line=eligible[k][i]['line'],message=message))
            if not invalid:
                raise RuntimeError('Unattributed native frontend diagnostic: '+str(errors[:3]))
            for k,indices in invalid.items():
                eligible[k]=[c for i,c in enumerate(eligible[k]) if i not in indices]
    p.rep.dump(audit_path or OUT/'types.json',dict(rejected=rejected,calls=eligible))
    return eligible


def variants(calls):
    result={}
    earlier=[i for i,c in enumerate(calls) if c['earlier']]
    for label,indices in [('all',range(len(calls))),('earlier',earlier),
                          ('first-four',range(min(4,len(calls)))),('first',range(min(1,len(calls))))]:
        key=tuple(indices)
        if key:
            result.setdefault(key,label)
    return result


def screen_file(file,ids,cat,meta,calls,*,menus=None):
    source=(p.SRC/file).read_bytes()
    spans=[]
    choices={}
    chunks=[]
    cursor=0
    current_line=1
    for k in sorted(ids,key=lambda key:meta[key]['body_end']):
        m=meta[k]
        decl=cat.target_by_pos[file,m['line'],m['name']]
        stop=m['body_end']
        unchanged=source[cursor:stop]
        chunks.append(unchanged)
        current_line+=unchanged.count(b'\n')
        header=source[decl.node.start_byte:m['body_start']].decode()
        # Local clones only screen packages. Final acceptance always uses the original declaration.
        header=re.sub(r'\bbroadcast\s+(?=proof\s+fn)','',header)
        packages=variants(calls[k]) if menus is None else menus[k]
        for indices,label in packages.items():
            name='sys_cert_'+str(len(spans))
            head,count=re.subn(r'\bfn\s+'+re.escape(decl.name)+r'\b','fn '+name,header,count=1)
            if count!=1:
                raise ValueError('cannot rename probe '+k)
            content=('\n'+head+proof([calls[k][i] for i in indices])+'\n').encode()
            start=current_line+1
            current_line+=content.count(b'\n')
            spans.append((start,current_line-1,k,label))
            choices[k,label]=indices
            chunks.append(content)
        cursor=stop
    if not spans:
        return {},dict(probes=0)
    chunks.append(source[cursor:])
    with scratch() as td:
        work=Path(td)
        copy_source(work)
        (work/file).write_bytes(b''.join(chunks))
        try:
            outcome=p.verify(work,file,'sys_cert_*')
        except subprocess.TimeoutExpired:
            outcome=dict(verified=False,summary='timeout',errors=[],exit=None)
    bad={}
    for err in outcome['errors']:
        for f,line,*_ in err['spans']:
            if f.replace('\\','/')!=file:
                continue
            for start,end,k,label in spans:
                if start<=line<=end:
                    bad[k,label]=err['message']
    tally=re.search(r'(\d+) verified, (\d+) errors',outcome['summary'])
    # No screening success is inferred after a frontend error, an unexplained error,
    # or a zero/missing query count. Fall back to real-name checking in those cases.
    resolved=bool(tally and int(tally[1])+int(tally[2])==len(spans) and len(bad)==int(tally[2]))
    keep=defaultdict(list)
    for (k,label),indices in choices.items():
        if not resolved or (k,label) not in bad:
            keep[k].append(indices)
    record=dict(probes=len(spans),resolved=resolved,summary=outcome['summary'],seconds=outcome.get('seconds'),
                diagnostics=[dict(id=k,variant=label,message=message) for (k,label),message in bad.items()],
                extra=outcome['errors'][:2] if not resolved else [])
    return dict(keep),record


def original_candidate(k,choices,calls,meta):
    m=meta[k]
    checks=[]
    memo={}
    with scratch() as td:
        work=Path(td)
        copy_source(work)
        def test(indices):
            key=tuple(indices)
            if key in memo:
                return memo[key]
            body=proof([calls[i] for i in key])
            install(work,p.SRC,{k:body},meta)
            try:
                r=p.verify(work,m['file'],m['name'])
            except subprocess.TimeoutExpired:
                r=dict(verified=False,summary='timeout',errors=[])
            checks.append(dict(indices=list(key),summary=r['summary'],verified=r['verified'],
                               diagnostic=[e['message'] for e in r['errors'][:3]]))
            memo[key]=r['verified']
            return memo[key]
        winner=None
        for trial_plan in sorted(set(tuple(q) for q in choices),key=lambda q:(len(q),q)):
            if test(trial_plan):
                winner=trial_plan
                break
        if winner is not None:
            # Group deletion uses only native outcomes. Keep each accepted deletion
            # and stop with a checked sufficient set when the reduction budget is exhausted.
            window=max(1,(len(winner)+1)//2)
            attempts=0
            while window and winner and attempts<8:
                start=0
                while start<len(winner) and attempts<8:
                    short=winner[:start]+winner[start+window:]
                    attempts+=1
                    if test(short):
                        winner=short
                    else:
                        start+=window
                window//=2
    picked=None if winner is None else [calls[i] for i in winner]
    record=dict(id=k,checks=checks,picked=picked)
    print('individual',m['name'],None if picked is None else len(picked),flush=True)
    return record


def main():
    p.rep.environment()
    cat=Catalog('cortenmm')
    meta={r['id']:r for r in cat.tasks}
    raw={r['id']:r['candidates'] for r in load(OUT/'plans.json')}
    if set(meta)!=set(raw) or len(meta)!=114:
        raise ValueError('Cohort mismatch')
    old=load(OLD/'cortenmm-replay.json')
    base={k:old['picked'][k]['body'] for k in old['joint']}
    calls=filter_types(raw,meta)
    print('typed',sum(map(len,calls.values())),flush=True)
    grouped=defaultdict(list)
    for k,m in meta.items():
        if k not in base and calls[k]:
            grouped[m['file']].append(k)
    def screen(file):
        path=OUT/('screen-'+file.replace('/','_')+'.json')
        choices,events=screen_file(file,grouped[file],cat,meta,calls)
        p.rep.dump(path,dict(choices=choices,native=events))
        print('screen',file,len(choices),events.get('summary'),flush=True)
        return choices
    choices={}
    with ThreadPoolExecutor(max_workers=4) as pool:
        for result in pool.map(screen,grouped):
            choices.update(result)
    def solve(k):
        row=original_candidate(k,choices[k],calls[k],meta)
        p.rep.dump(OUT/('real-'+str(list(meta).index(k))+'.json'),row)
        return row
    with ThreadPoolExecutor(max_workers=4) as pool:
        results=list(pool.map(solve,choices))
    new={row['id']:row['picked'] for row in results if row['picked'] is not None}
    bodies={k:proof(v) for k,v in new.items()}
    def together(additions):
        return trial('cortenmm',{**base,**additions},meta)[0]
    first=together(bodies)
    accepted=dict(bodies)
    final=first
    if not first['verified']:
        accepted={}
        for k in sorted(bodies,key=lambda key:(len(new[key]),key)):
            if together({**accepted,k:bodies[k]})['verified']:
                accepted[k]=bodies[k]
        final=together(accepted)
    if not final['verified']:
        raise ValueError('Joint native certification failed')
    rows=[]
    for k,m in meta.items():
        rows.append(dict(id=k,file=m['file'],generated=len(raw[k]),typed=len(calls[k]),prior=int(k in base),
                         actual_name_tested=int(k in choices),independent_new=int(k in new),joint_new=int(k in accepted),
                         calls_in_new=len(new[k]) if k in new else '',joint=int(k in base or k in accepted)))
    with (OUT/'targets.csv').open('w',encoding='utf-8-sig',newline='') as stream:
        writer=csv.DictWriter(stream,fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    p.rep.dump(OUT/'joint.json',dict(prior=list(base),first=first,independent=new,added=accepted,native=final))
    print('joint',len(base)+len(accepted),'new',len(accepted),final['summary'],flush=True)


if __name__=='__main__':
    main()
