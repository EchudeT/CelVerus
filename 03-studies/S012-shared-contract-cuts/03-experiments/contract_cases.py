"""Compile bounded contract cases and typed arithmetic leaves from the target header alone."""
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json
import argparse
import os
import re
import subprocess

import path_induction as p
import pivot_search as pivot
from blind_system import masked_project
from system_contracts import clean
from system_native import scratch, load
from witness_native import inventory, trial, install
from system_native import copy_source

OUT=p.STUDY/'04-results/20261119-021/01-outputs'
TASKS=p.STUDY.parents[1]/'90-resources/benchmarks/verusage/upstream/benchmarks/VeruSAGE-Bench/tasks'
EXTRACTED_VERUS=p.rep.VENDOR/'verus-0.2025.11.30.840fa61/verus-x86-win/verus.exe'
OPS={'<','<=','>','>=','=='}
BITS=re.compile(r'<<|>>|(?<!&)&(?!&)|(?<!\|)\|(?!\|)|\^')


def intervals(params,req):
    bounds={name:[0 if ty in ('u8','u16','u32','u64','usize','nat') else None,None]
            for name,ty in params.items()}
    def literal(node):
        token=p.txt(p.unwrap(node)).replace('_','')
        if re.fullmatch(r'-?\d+',token):
            return int(token)
    def add(a,op,b):
        name=p.txt(p.unwrap(a))
        value=literal(b)
        if name not in bounds or value is None:
            return
        lo,hi=bounds[name]
        if op in ('>','>=','=='):
            v=value+int(op=='>')
            lo=v if lo is None else max(lo,v)
        if op in ('<','<=','=='):
            v=value-int(op=='<')
            hi=v if hi is None else min(hi,v)
        bounds[name]=[lo,hi]
    def scan(n):
        n=p.unwrap(n)
        if n.type!='binary_expression':
            return n
        left,right=p.arg(n,'left'),p.arg(n,'right')
        op=next((p.txt(c) for c in n.children if p.txt(c) in OPS|{'&&'}),None)
        if op=='&&':
            scan(left)
            scan(right)
        if op in OPS:
            # In a < b <= c the left child is the comparison a < b.
            l=scan(left) if left.type=='binary_expression' else left
            add(l,op,right)
            add(right,{'<':'>','<=':'>=','>':'<','>=':'<=','==':'=='}[op],l)
            return right
        return n
    for n in req:
        scan(n)
    return {k:(a,b) for k,(a,b) in bounds.items() if a is not None and b is not None and 0<=b-a<16}


def menu(node):
    args=p.arg(node,'parameters')
    params=dict(p.params(args))
    names=set(params)|{'self'}
    goals=[clean(p.txt(n)) for n in p.clause(node,'ensures') if not n.type.endswith('comment')]
    req=[n for n in p.clause(node,'requires') if not n.type.endswith('comment')]
    if not goals or any(re.search(r'\b(forall|exists|choose|let|old)\b|=>\s*\{|\|[A-Za-z_]\w*\s*:',g) for g in goals):
        return None
    if any(len(g)>600 for g in goals):
        return None
    def variables(g):
        return names & set(re.findall(r'(?<![\w.:])\b\w+\b',g))
    def leaves(gs,mode):
        result=[]
        for g in gs:
            tactic=''
            if mode=='compute' or not variables(g):
                tactic=' by (compute)'
            if mode=='bits' and BITS.search(g):
                tactic=' by (bit_vector)'
            result.append('assert('+g+')'+tactic+';')
        return ' '.join(result)
    opts=[]
    for name,(lo,hi) in intervals(params,req).items():
        if not any(name in variables(g) for g in goals):
            continue
        pattern=re.compile(r'(?<![\w.:])\b'+re.escape(name)+r'\b')
        bodies=[]
        for mode in ('compute','plain'):
            parts=[]
            for n in range(lo,hi+1):
                actual=f'({n} as {params[name]})'
                next_goals=[pattern.sub(actual,g) for g in goals]
                parts.append(f'if {name} == {actual} {{ '+leaves(next_goals,mode)+' }')
            bodies.append('{\n'+' else '.join(parts)+' else { assert(false); }\n}')
        opts.append(dict(pivot=name,description=f'{name} from {lo} through {hi}',
                         menu=list(dict.fromkeys(bodies)),width=hi-lo+1))
    if not opts:
        if any(BITS.search(g) for g in goals):
            opts.append(dict(pivot='bits',description='machine-word identities',menu=['{ '+leaves(goals,'bits')+' }'],width=1))
        elif all(not variables(g) for g in goals):
            opts.append(dict(pivot='closed',description='closed contract expressions',menu=['{ '+leaves(goals,'compute')+' }'],width=1))
    opts.sort(key=lambda o:(o['width'],o['pivot']))
    return dict(options=opts[:3],goal=min(goals,key=len)) if opts else None


def prompt(row):
    opts=sorted(row['options'],key=lambda o:o['pivot'])
    return '\n'.join(['Which finite argument should be specialized to simplify this goal?',row['goal'],
                     *(str(i)+'. '+o['description'] for i,o in enumerate(opts)),
                     'Reply only {"pivot":NUMBER} or {"abstain":true}.']),opts


def prepare():
    cohorts={}
    with masked_project():
        frozen,items=p.inventory()
        active={(t['file'],t['name'],t['line']) for t in frozen if t['active']}
        cohorts['cortenmm']={f'{it.file}#{it.name}@{it.node.start_point.row+1}':menu(it.node)
            for it in items if (it.file,it.name,it.node.start_point.row+1) in active}
    ma={}
    positions={}
    for path in sorted(TASKS.glob('MA__*.rs')):
        # The official missing-proof input is the only external source opened.
        data=path.read_bytes()
        name=path.stem.split('__')[-1]
        candidates=[n for n in p.rep.walk(p.rep.syntax().parse(data).root_node)
                    if n.type=='function_item' and p.txt(p.arg(n,'name'))==name and p.arg(n,'body')]
        node=candidates[0] if len(candidates)==1 else None
        body=p.arg(node,'body') if node else None
        proof=node is not None and re.search(rb'\bproof\s+fn\s+',data[node.start_byte:body.start_byte])
        ma[path.stem]=menu(node) if proof else None
        if proof:
            positions[path.stem]=(body.start_byte,body.end_byte)
    cohorts['allocator']=ma
    if len(ma)!=89 or len(cohorts['cortenmm'])!=114:
        raise ValueError('Cohort mismatch')
    p.rep.dump(OUT/'spaces.json',cohorts)
    return cohorts,positions


def ma_check(work,source):
    file=work/'case.rs'
    file.write_bytes(source)
    env=dict(os.environ,RUSTUP_HOME=str(p.rep.VENDOR/'rustup'),RUSTUP_TOOLCHAIN='1.91.0')
    native=subprocess.run([str(EXTRACTED_VERUS),'--crate-type','lib','--num-threads','1',
                           '--error-format=json',str(file)],cwd=work,env=env,capture_output=True,timeout=35)
    summary=native.stdout.decode(errors='replace').strip()
    errors=[json.loads(v) for v in native.stderr.splitlines() if v.startswith(b'{')]
    errors=[x for x in errors if x.get('level')=='error' and not x['message'].startswith('aborting')]
    return dict(verified=native.returncode==0 and bool(re.search(r'[1-9]\d* verified, 0 errors',summary)),
                summary=summary,errors=[x['message'] for x in errors[:3]],
                assertion_lines=[sp['line_start'] for e in errors if 'assertion failed' in e['message']
                                 for sp in e.get('spans',[]) if sp.get('is_primary')])


def main():
    p.rep.environment()
    cohorts,positions=prepare()
    choices={}
    for repo,rows in cohorts.items():
        seen=set()
        picked=[]
        for k,r in sorted(rows.items()):
            if r and len(r['options'])>1:
                question=prompt(r)[0]
                if question not in seen and len(question)<=800 and len(picked)<4:
                    picked.append(k)
                    seen.add(question)
        with ThreadPoolExecutor(max_workers=2) as workers:
            replies=list(workers.map(lambda k:pivot.query(k,rows[k],prompt),picked))
        choices.update({r['id']:r for r in replies})
        print(repo,'targets',len(rows),'nonempty',sum(map(bool,rows.values())),'questions',len(replies),flush=True)
    p.rep.dump(OUT/'responses.json',list(choices.values()))
    meta={m['id']:m for m in inventory('cortenmm')}
    def solve(job):
        repo,k,row=job
        bodies=sorted({b for o in row['options'] for b in o['menu']}) if row else []
        record=dict(repo=repo,id=k,checks={})
        if not bodies and (repo=='cortenmm' or k not in positions):
            return record
        with scratch() as temp:
            work=Path(temp)
            if repo=='cortenmm':
                copy_source(work)
                m=meta[k]
                def check(body):
                    install(work,p.SRC,{k:body},meta)
                    r=p.verify(work,m['file'],m['name'],timeout=35)
                    return dict(verified=r['verified'],summary=r['summary'],errors=[e['message'] for e in r['errors'][:2]])
            else:
                source=(TASKS/(k+'.rs')).read_bytes()
                a,b=positions[k]
                def check(body):
                    return ma_check(work,source[:a]+body.encode()+source[b:])
                bodies=['{}',*bodies]
            for body in bodies:
                try:
                    record['checks'][body]=check(body)
                except subprocess.TimeoutExpired:
                    record['checks'][body]=dict(verified=False,summary='timeout',errors=[])
            if repo=='allocator' and any(r['verified'] for r in record['checks'].values()):
                try:
                    neg=check('{\nassert(false);\n}')
                    line=source[:a].count(b'\n')+2
                    record['live']=not neg['verified'] and line in neg['assertion_lines']
                except subprocess.TimeoutExpired:
                    record['live']=False
        return record
    jobs=[(repo,k,r) for repo,rows in cohorts.items() for k,r in rows.items()]
    with ThreadPoolExecutor(max_workers=4) as workers:
        checks=list(workers.map(solve,jobs))
    p.rep.dump(OUT/'checks.json',checks)
    score(cohorts,choices,checks)


def score(cohorts,choices,checks):
    meta={m['id']:m for m in inventory('cortenmm')}
    incoming=load(OUT.parent.parent/'20261119-019/01-outputs/model-bodies.json')
    result={}
    cache={}
    traces=[]
    proof_targets=sum(r['repo']=='allocator' and '{}' in r['checks'] for r in checks)
    def together(edits):
        merged={**incoming,**edits}
        signature=tuple(sorted(merged.items()))
        if signature not in cache:
            native,blame=trial('cortenmm',merged,meta)
            traces.append(dict(count=len(merged), changed=sorted(edits),native=native,blame=dict(blame)))
            cache[signature]=native
        return cache[signature]
    for arm in ('static','model','union'):
        found=defaultdict(dict)
        for record in checks:
            repo,k=record['repo'],record['id']
            row=cohorts[repo][k]
            if not row or (repo=='allocator' and not record.get('live')):
                continue
            opts=row['options']
            if arm=='static' or (arm=='model' and k not in choices):
                opts=opts[:1]
            elif arm=='model':
                opts=[o for o in opts if o['pivot']==choices[k]['chosen']]
            passed=[b for o in opts for b in o['menu'] if record['checks'][b]['verified']]
            if passed:
                found[repo][k]=min(passed,key=lambda b:(len(b),b))
        additions={k:b for k,b in found['cortenmm'].items() if k not in incoming}
        edits=dict(additions)
        native=together(edits)
        if not native['verified']:
            replacements={k:b for k,b in found['cortenmm'].items() if k in incoming and b!=incoming[k]}
            if together({**edits,**replacements})['verified']:
                edits.update(replacements)
            else:
                edits={}
                for k,b in sorted(additions.items()):
                    attempt={**edits,k:b}
                    if together(attempt)['verified']:
                        edits=attempt
            native=together(edits)
        if not native['verified']:
            raise RuntimeError('Could not certify even the incoming portfolio')
        additions={k:b for k,b in edits.items() if k not in incoming}
        empty={r['id'] for r in checks if r['repo']=='allocator' and r.get('live') and r['checks']['{}']['verified']}
        ma=found['allocator']
        result[arm]=dict(cortenmm_count=len(incoming)+len(additions),cortenmm_added=additions,
                         replacements={k:b for k,b in edits.items() if k in incoming},
                         cortenmm_independent=sorted(found['cortenmm']),native=native,
                         allocator_proof_targets=proof_targets,allocator_empty=sorted(empty),
                         allocator_added={k:b for k,b in ma.items() if k not in empty},allocator_count=len(empty|ma.keys()))
    p.rep.dump(OUT/'results.json',result)
    p.rep.dump(OUT/'joint-attempts.json',traces)
    p.rep.dump(OUT/'bodies.json',{**incoming,**result['model']['replacements'],**result['model']['cortenmm_added']})
    print('joint',[(a,r['cortenmm_count'],r['allocator_count']) for a,r in result.items()],flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--score-only',action='store_true')
    if parser.parse_args().score_only:
        p.rep.environment()
        score(load(OUT/'spaces.json'),{r['id']:r for r in load(OUT/'responses.json')},load(OUT/'checks.json'))
    else:
        main()
