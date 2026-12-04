"""Run the contract search on the exact files previously supplied to official AutoVerus."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import time

import contract_cases
import fact_join
import induction_space
import path_induction as p
import pivot_search
import transition_join
from system_contracts import Grounder, clauses, clean
from system_native import proof, scratch, variants
from witness_index import Catalog
from witness_search import Screen

RUN = p.STUDY / '04-results/20261119-022'
OUT = RUN / '01-outputs'
ROOT = p.STUDY.parents[1]
adapter = ROOT / '03-studies/S004-obligation-bridge-repair/02-src/verus_repair.py'
spec = importlib.util.spec_from_file_location('native_extracted', adapter)
native = importlib.util.module_from_spec(spec)
spec.loader = importlib.util.LazyLoader(spec.loader)
spec.loader.exec_module(native)
LIBRARY = ROOT / '90-resources/vendor' / 'verus-0.2026.08.30/vstd'
MODEL = 'glm-5.3-flash'
LIMIT = 1200


def read(path):
    return json.loads(path.read_text(encoding='utf-8-sig'))


def source(row):
    raw = (ROOT / row['input']).read_bytes()
    if hashlib.sha256(raw).hexdigest() != row['sha256']:
        raise ValueError('Input hash mismatch for ' + row['task'])
    return raw


def target_of(cat, row):
    eligible = []
    for d in cat.target_by_pos.values():
        body = p.arg(d.node, 'body')
        if not body or d.mode == 'spec' or d.name == 'main':
            continue
        previous = d.node.prev_named_sibling
        attrs = []
        while previous and previous.type in ('attribute_item', 'line_comment', 'block_comment'):
            attrs.append(previous.text)
            previous = previous.prev_named_sibling
        if b'external_body' in b' '.join(attrs) or b'unimplemented!' in body.text:
            continue
        eligible.append(d)
    if 'target_key' in row:
        eligible = [d for d in eligible if d.key == row['target_key']]
    elif row['benchmark'] == 'VeruSAGE-Bench':
        tail = row['task'].split('__')[-1]
        exact = [d for d in eligible if d.name == tail]
        suffix = [d for d in eligible if tail.endswith('_' + d.name)]
        eligible = exact or suffix or eligible
    return eligible[0] if len(eligible) == 1 else None


def loop_bodies(target, original):
    """Transport an exit bound or quantified exit postcondition to an increasing loop cursor."""
    body = p.arg(target.node, 'body')
    loops = [n for n in p.rep.walk(body) if n.type == 'while_expression']
    if len(loops) != 1:
        return []
    loop, = loops
    guard = p.arg(loop, 'condition')
    block = p.arg(loop, 'body')
    if guard is None or block is None or b'invariant' in loop.text[:block.start_byte-loop.start_byte]:
        return []
    match = re.fullmatch(r'\s*(\w+)\s*(?:<|!=)\s*(.+?)\s*', p.txt(guard), re.S)
    if not match:
        return []
    cursor, bound = match.groups()
    if not re.search(r'\b'+re.escape(cursor)+r'\s*(?:\+=\s*1|=\s*'+re.escape(cursor)+r'\s*\+\s*1)', p.txt(block)):
        return []
    prefix = original[:loop.start_byte-body.start_byte].decode()
    fixed = [clean(p.txt(n)) for n in clauses(target,'requires')
             if len(n.text) <= 160 and not set(re.findall(r'\b\w+\b',p.txt(n))) &
             set(re.findall(r'\b(\w+)\s*(?:[+\-*/]?=)(?!=)',p.txt(block)))]
    synonyms = [bound]
    for name, value in re.findall(r'\blet\s+(\w+)(?:\s*:[^=;]+)?\s*=\s*([^;]+);',prefix):
        if name == bound:
            synonyms.append(value.strip())
            fixed.append(name+' == '+value.strip())
    invariants = [cursor+' <= '+bound, *fixed]
    ret = p.arg(target.node, 'return_type')
    tail = body.named_children[-1] if body.named_children else None
    result_id = re.match(r'\(\s*(\w+)\s*:',p.txt(ret)) if ret else None
    out = p.txt(tail) if tail and tail.type=='identifier' else None
    for goal in clauses(target,'ensures'):
        text = clean(p.txt(goal))
        if result_id and re.search(r'\b'+result_id[1]+r'\b',text):
            if not out:
                continue
            text = re.sub(r'\b'+result_id[1]+r'\b',out,text)
        if text.startswith('forall') and len(text)<=320:
            for endpoint in synonyms:
                text = re.sub(r'(<\s*)'+re.escape(endpoint)+r'(?![\w(])',lambda m:m[1]+cursor,text)
            invariants.append(text)
    if out and re.search(r'\b'+re.escape(out)+r'\.push\(',p.txt(block)):
        invariants.append(out+'.len() == '+cursor)
    at = block.start_byte-body.start_byte
    return [(original[:at]+('\n invariant\n'+',\n'.join(dict.fromkeys(lines))+',\n').encode()+
             original[at:]).decode() for lines in ([cursor+' <= '+bound],invariants)]


def make_space(row, raw=None):
    cat = Catalog.from_extracted(source(row) if raw is None else raw, LIBRARY)
    t = target_of(cat,row)
    if t is None:
        return dict(name=None,core=[],families=[])
    body = p.arg(t.node,'body')
    original = body.text
    meta = dict(id=row['task'],file=t.file,name=t.name,line=t.line)
    engine = Grounder(cat)
    items = {}
    def expand(candidate):
        if t.mode=='proof' and not original.strip(b'{} \t\r\n'):
            return candidate
        if re.search(r'\bproof\s+fn\b',candidate):
            return None
        block = candidate if t.mode=='exec' else candidate[1:-1]
        prefix = ('proof '+block) if t.mode=='exec' else block
        return '{\n'+prefix+'\n'+original[1:].decode()
    def add(label,b):
        value = expand(b)
        if value and value!=original.decode():
            items.setdefault(value,label)
    for plan in Screen(cat).target(meta)['plans']:
        add(plan['kind'],plan['body'])
    bindings = engine.target(meta)['candidates']
    for indices,label in variants(bindings).items():
        add('grounded-'+label,proof([bindings[i] for i in indices]))
    for b in loop_bodies(t,original) if t.mode=='exec' else ():
        items.setdefault(b,'loop-prefix')
    laws = pivot_search.broadcast_interface(engine)
    forms = {d:tuple([engine.term(n,d) for n in clauses(d,k)] for k in ('requires','ensures'))
             for d in engine.rules}
    problem = fact_join.local_problem(engine,forms,meta)
    relation,_ = fact_join.spaces(problem,problem['calls'])
    spaces = [(fact_join,relation,True),(pivot_search,pivot_search.options(engine,t,laws),True),
              (transition_join,transition_join.target_space(engine,t),False),
              (induction_space,induction_space.prepare_target(engine,t),False),
              (contract_cases,contract_cases.menu(t.node),False)]
    families = []
    for module,space,statements in spaces:
        if not space:
            continue
        question,ordered = module.prompt(space)
        options = {}
        for opt in ordered:
            bs = [expand('{\n'+b+'\n}' if statements else b) for b in opt['menu']]
            options[opt['pivot']] = list(dict.fromkeys(b for b in bs if b))
        families.append(dict(kind=module.__name__,prompt=question,options=options,order=[o['pivot'] for o in ordered],
                             default=space['options'][0]['pivot']))
    Grounder.lookup.cache_clear()
    return dict(name=t.name,mode=t.mode,start=body.start_byte,end=body.end_byte,
                core=[dict(kind=v,body=k) for k,v in items.items()],families=families)


def choose(family):
    try:
        response = pivot_search.api.call(MODEL,[dict(role='user',content=family['prompt'])],768,'low',60)
    except Exception as exc:
        status = re.search(r'HTTP (\d+)',str(exc))
        return dict(status='unavailable',error=type(exc).__name__,http=status[1] if status else None)
    record = dict(status='invalid',response=response)
    if response['returned_model']!=MODEL or response['status']!='completed':
        return record
    try:
        parsed = json.loads(response['text'])
    except ValueError:
        return record
    if parsed=={'abstain':True}:
        return dict(record,status='abstain')
    if isinstance(parsed,dict) and set(parsed)=={'pivot'} and type(parsed['pivot']) is int:
        i = parsed['pivot']
        if 0<=i<len(family['order']):
            return dict(record,status='valid',choice=family['order'][i])
    return record


def verify_one(original, modified, seconds):
    original = original.replace('\r\n','\n')
    modified = modified.replace('\r\n','\n')
    with scratch() as work:
        tool = native.SourceTools(original,Path(work),max_checks=1)
        tool.source = modified
        tool.path.write_text(modified,encoding='utf-8')
        tool.verify(seconds)
        return {k:v for k,v in tool.checks[0].items() if k!='diagnostic'}


def solve(row):
    dest = OUT/'tasks'/(row['task']+'.json')
    if dest.exists():
        return read(dest)
    start = time.perf_counter()
    raw = source(row)
    space = make_space(row)
    candidates = {r['body']:r['kind'] for r in space['core']}
    eligible = [f for f in space['families'] if len(f['order'])>1 and len(f['prompt'])<=900]
    selected = min(eligible,key=lambda f:(-len(f['order']),len(f['prompt']),f['kind']),default=None)
    answer = choose(selected) if selected else None
    for f in space['families']:
        key = answer.get('choice',f['default']) if f is selected else f['default']
        for b in f['options'][key]:
            candidates.setdefault(b,f['kind'])
    result = dict(task=row['task'],name=space['name'],mode=space.get('mode'),packages=len(candidates),
                  families=[dict(kind=f['kind'],width=len(f['order'])) for f in space['families']],
                  question=selected['prompt'] if selected else None, answer=answer, checks=[],accepted=False)
    for body,kind in candidates.items():
        remaining = LIMIT-(time.perf_counter()-start)
        if remaining<1:
            break
        candidate = raw[:space['start']]+body.encode()+raw[space['end']:]
        checked = verify_one(raw.decode(),candidate.decode(),remaining)
        result['checks'].append(dict(kind=kind,body_sha256=hashlib.sha256(body.encode()).hexdigest(),**checked))
        if checked['accepted'] and time.perf_counter()-start<=LIMIT:
            result.update(accepted=True,body=body,region=[space['start'],space['end']])
            break
    result['seconds']=round(time.perf_counter()-start,3)
    p.rep.dump(dest,result)
    print('scored',row['task'],len(result['checks']),result['accepted'],flush=True)
    return result


def score_one(row):
    a = read(OUT/'tasks'/(row['task']+'.json'))
    directory = (ROOT/row['input']).parent
    receipt = read(directory/'result.json')
    if receipt['task'] != row['task'] or receipt['arm'] != 'autoverus':
        raise ValueError('Mismatched receipt')
    raw = source(row)
    original = raw.decode()
    initial = verify_one(original, original, LIMIT)
    ours_replay = None
    if a['accepted']:
        start,end = a['region']
        candidate = (raw[:start]+a['body'].encode()+raw[end:]).decode()
        ours_replay = verify_one(original, candidate, LIMIT)
        if not ours_replay['accepted']:
            raise RuntimeError('Exported proof failed replay: '+row['task'])
    replay = None
    if receipt['accepted']:
        file = directory/receipt['final_candidate']
        replay = verify_one(original, file.read_text(encoding='utf-8'), LIMIT)
        if not replay['accepted']:
            raise RuntimeError('Baseline replay disagrees: '+row['task'])
    return dict(task=row['task'], benchmark=row['benchmark'], group=row['group'],
                initial=initial, ours=a['accepted'], ours_replay=ours_replay,
                baseline=bool(receipt['accepted'] and receipt['seconds'] <= LIMIT), baseline_replay=replay,
                baseline_model=receipt['model'], baseline_stop=receipt.get('stop'),
                baseline_calls=len(receipt['calls']), baseline_seconds=receipt['seconds'],
                ours_seconds=a['seconds'], ours_checks=len(a['checks']), packages=a['packages'],
                model_status=(a['answer'] or {}).get('status'))


def score(cohort):
    with ThreadPoolExecutor(max_workers=2) as workers:
        rows = list(workers.map(score_one,cohort))
    p.rep.dump(OUT/'paired.json',rows)
    for benchmark in sorted({r['benchmark'] for r in rows}):
        group=[r for r in rows if r['benchmark']==benchmark]
        print(benchmark,len(group),Counter((r['ours'],r['baseline']) for r in group),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--score-only',action='store_true')
    args=parser.parse_args()
    cohort=read(RUN/'cohort.json')
    (OUT/'tasks').mkdir(exist_ok=True,parents=True)
    if not args.score_only:
        library = Catalog.from_extracted(b'',LIBRARY)
        with ThreadPoolExecutor(max_workers=2) as pool:
            list(pool.map(solve,cohort))
    score(cohort)
