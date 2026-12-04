"""Prepare and run all 104 MathSpec proof-completion targets with official KVerus."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
import tomllib

STUDY = Path(__file__).resolve().parents[1]
ROOT = STUDY.parents[1]
WORKSPACE = ROOT.parents[1]
VENDOR = ROOT/'90-resources/vendor'
BASELINE = ROOT/'04-baseline/kverus'
SOURCE = VENDOR/'verus-mathspec-kverus/benchmark'
VERUS = VENDOR/'verus-0.2026.05.17'
PROCESSOR = VENDOR/'build/promex-verus/release/PromeX-Verus.exe'
PYTHON = VENDOR/'python/kverus/Scripts/python.exe'
RUN = STUDY/'04-results/20261116-001'
CACHE = WORKSPACE/'.cache/s008-kverus/20261116-001'
SHARED = RUN/'shared'
MISSING_PROOF = b'{\n    admit();\n}'


def dump(path, value):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(json.dumps(value,ensure_ascii=False,indent=2),encoding='utf-8')


def sha(data):
    return hashlib.sha256(data).hexdigest()


def environment():
    os.environ.update(RUSTUP_HOME=str(VENDOR/'rustup'), CARGO_HOME=str(VENDOR/'cargo'),
                      RUSTUP_TOOLCHAIN='1.95.0', TEMP=str(WORKSPACE/'.cache'),
                      TMP=str(WORKSPACE/'.cache'), PYTHONUTF8='1',
                      NLTK_DATA=str(VENDOR/'python/nltk_data'), ANONYMIZED_TELEMETRY='False')
    os.environ.update(USE_TORCH='0', USE_TF='0')
    os.environ['PATH'] = str(VENDOR/'rustup/toolchains/1.95.0-x86_64-pc-windows-msvc/bin')+os.pathsep+os.environ['PATH']


def syntax():
    from tree_sitter import Language,Parser
    import tree_sitter_verus
    return Parser(Language(tree_sitter_verus.language()))


def walk(node):
    yield node
    for child in node.children:
        yield from walk(child)


def tokens(parser,data):
    def leaves(node):
        if 'comment' in node.type:return
        if not node.children:
            yield node.text
        else:
            for child in node.children:yield from leaves(child)
    return list(leaves(parser.parse(data).root_node))


def targets():
    parser=syntax()
    found=[]
    for path in sorted((SOURCE/'src').rglob('*.rs')):
        data=path.read_bytes()
        for node in walk(parser.parse(data).root_node):
            if node.type!='function_item': continue
            body=node.child_by_field_name('body')
            if body is None or not re.search(rb'\bproof\s+fn\b',data[node.start_byte:body.start_byte]): continue
            name=node.child_by_field_name('name').text.decode()
            rel=path.relative_to(SOURCE).as_posix()
            found.append(dict(id=f'{len(found)+1:03d}-{name}',file=rel,name=name,
                              line=node.start_point.row+1,body_start=body.start_byte,body_end=body.end_byte,
                              source_sha256=sha(data),signature_sha256=sha(data[node.start_byte:body.start_byte]),
                              input_sha256=sha(data[:body.start_byte]+MISSING_PROOF+data[body.end_byte:])))
    assert len(found)==104, len(found)
    return found


def write_config():
    cfg=f'''[comprehender]
embedding_llm = "embedding_llm"
retrieve_top_k = 10
[refiner]
refinement_rounds = 10
validate_code = false
enable_report = false
[llm]
default_llm = "cloud_llm"
validate_llm = false
enable_log = true
[llm.cloud_llm]
llm_type = "openai"
base_url = "http://127.0.0.1/transport-adapted"
api_key = ""
model = "glm-5.3-flash"
temperature = 0.5
max_tokens = 16384
timeout = 600
retry_times = 3
is_stream = true
[llm.embedding_llm]
llm_type = "ollama"
host = "127.0.0.1"
port = 11535
model = "nomic-embed-text"
max_tokens = 8192
timeout = 600
retry_times = 3
[paths]
verus_dir = "{VERUS.as_posix()}"
verus_processor = "{PROCESSOR.as_posix()}"
'''
    (RUN/'config.toml').write_text(cfg,encoding='utf-8')


def make_fvt(name, crate, out, base, verify_cmd='', docs=None, database=None):
    return f'''[{name}]
language = "rust"
fvt_tool = "verus"
crate_path = {json.dumps(crate.as_posix(),ensure_ascii=False)}
output_path = {json.dumps(out.as_posix(),ensure_ascii=False)}
database_path = {json.dumps((database or RUN/'shared').as_posix(),ensure_ascii=False)}
document_paths = {json.dumps([p.as_posix() for p in (docs or [])],ensure_ascii=False)}
level = "function"
verify_base_path = {json.dumps(base.as_posix(),ensure_ascii=False)}
verify_cmd = {json.dumps(verify_cmd,ensure_ascii=False)}
'''


def prepare():
    RUN.mkdir(parents=True,exist_ok=True)
    frozen=targets()
    manifest=dict(
        source_commit='c6fbb0c4386670879020b7849602e27c3bd58db1',
        inclusion='Every concrete proof function body in the full original repository; trait declarations excluded',
        count=len(frozen),tasks=frozen)
    frozen_path=STUDY/'01-cases/mathspec-tasks.json'
    if frozen_path.exists():
        existing=json.loads(frozen_path.read_text(encoding='utf-8'))
        if any(existing.get(key)!=value for key,value in manifest.items()):
            raise RuntimeError('Current source differs from frozen task manifest')
    else:
        dump(frozen_path,manifest)
    write_config()
    dump(RUN/'environment.json',dict(python=sys.version,verus=json.loads((VERUS/'version.json').read_text()),
        kverus_commit='eb08a42fae875a9ee99bd90a49675c87351e1e85',
        promex_commit='123fbcfc6f9d4cfdb26eeb61f19e0666678fdb4c',
        processor_sha256=sha(PROCESSOR.read_bytes()),
        embedding_sha256=sha((VENDOR/'models/nomic-embed-text-v1.5/onnx/model.onnx').read_bytes()),
        task_manifest_sha256=sha((STUDY/'01-cases/mathspec-tasks.json').read_bytes()),
        adaptations=['Responses transport','Nomic v1.5 ONNX backend','Windows VFS physical-path normalization',
                     'Original multi-file crate verified by direct Verus command; Cargo dependency redirected to matching local vstd'],
        paper_differences=['glm-5.3-flash vs Sonnet4.0','2026.05.17 vs 20250813','one pass vs three-run union']))
    shutil.copy2(WORKSPACE/'.cache/kverus-mathspec-original-matched.log', RUN/'00-logs/original-repository.log')
    print(f'Frozen {len(frozen)} targets',flush=True)


def command(label, args, cwd, timeout=3600):
    label.parent.mkdir(parents=True,exist_ok=True)
    if label.with_suffix('.log').exists():
        attempt=1
        while label.with_name(label.name+f'.attempt{attempt}.log').exists():attempt+=1
        for ext in ['.log','.command.json','.exit.json']:
            old=label.with_suffix(ext)
            if old.exists():old.rename(label.with_name(label.name+f'.attempt{attempt}'+ext))
    dump(label.with_suffix('.command.json'),dict(command=[str(x) for x in args],cwd=str(cwd),timeout=timeout))
    start=time.perf_counter()
    with label.with_suffix('.log').open('w',encoding='utf-8') as f:
        proc=subprocess.Popen([str(x) for x in args],cwd=cwd,stdout=f,stderr=subprocess.STDOUT,
                              encoding='utf-8')
        try:
            proc.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            subprocess.run(['taskkill','/PID',str(proc.pid),'/T','/F'],stdout=subprocess.DEVNULL,
                           stderr=subprocess.DEVNULL)
            proc.wait()
            dump(label.with_suffix('.exit.json'),dict(exit_code=proc.returncode,
                seconds=time.perf_counter()-start,timeout=True))
            raise
    elapsed=time.perf_counter()-start
    dump(label.with_suffix('.exit.json'),dict(exit_code=proc.returncode,seconds=elapsed))
    return proc.returncode


def cli(label,fvt,*args,timeout=3600):
    configs=tomllib.loads(fvt.read_text(encoding='utf-8'))
    crate=Path(next(iter(configs.values()))['crate_path'])
    allowed=['--writable-source-root',str(crate)] if crate.is_relative_to(CACHE/'tasks') else []
    return command(label,[PYTHON,BASELINE/'responses_launcher.py','--trace-dir',str(label.parent/(label.name+'-api')),*allowed,
        '--','-D','--config',RUN/'config.toml','-F',fvt,*args],RUN,timeout)


def prepare_shared():
    import requests
    guide=CACHE/'database/CortenMM/code/tools/verus/source/docs/guide/src'
    guide.mkdir(parents=True,exist_ok=True)
    names=['while.md','break.md','exec_termination.md','recursion_loops.md','invariants.md','binary_search.md',
           'pervasive.md','integers.md','reference-as.md','reference-exec-signature.md','exec_spec.md',
           'container_bst_clone.md','equality.md','reference-global.md']
    available=[]
    for name in names:
        p=guide/name
        if not p.exists():
            r=requests.get('https://raw.githubusercontent.com/verus-lang/verus/e479cce36490b8fa4b0fd7755aa742aec354372c/source/docs/guide/src/'+name,timeout=40)
            if r.status_code==404:continue
            r.raise_for_status();p.write_bytes(r.content)
        available.append(p)
    cfg=RUN/'vstd.toml'
    cfg.write_text(make_fvt('vstd',VERUS/'vstd',RUN/'shared',RUN,docs=available),encoding='utf-8')
    if not (RUN/'shared/preprocessor/info.json').exists():
        if cli(RUN/'00-logs/vstd-preprocess',cfg,'preprocess','-F','vstd','--pool-size','8'):
            raise RuntimeError('Official vstd preprocessing failed')
    if cli(RUN/'00-logs/vstd-index',cfg,'comprehend','-F','vstd','--task','libpurp','--pool-size','2'):
        raise RuntimeError('Official Nomic/Chroma index creation failed')
    if not (RUN/'shared/comprehender/docs/loop.md').exists():
        if cli(RUN/'00-logs/verus-summary',cfg,'comprehend','-F','vstd','--task','summary','--pool-size','2'):
            raise RuntimeError('Official Verus knowledge summary failed')
    print('Shared official preprocessing, semantic index and Verus knowledge ready',flush=True)


def source_copy(folder):
    crate=folder/'benchmark'
    shutil.copytree(SOURCE/'src',crate/'src',dirs_exist_ok=True)
    (crate/'Cargo.toml').write_text('[package]\nname="benchmark"\nversion="0.1.0"\nedition="2021"\n[workspace]\n[dependencies]\nvstd={path='+json.dumps((VERUS/'vstd').as_posix(),ensure_ascii=False)+'}\n',encoding='utf-8')
    return crate


def verify(label,crate):
    return command(label,[VERUS/'verus.exe','--crate-type','lib','--num-threads','2','--error-format=json',
                           str(crate/'src/lib.rs')],crate,timeout=300)


def integrity(crate,task):
    parser=syntax()
    violations=[]
    for src in (SOURCE/'src').rglob('*.rs'):
        rel=src.relative_to(SOURCE)
        current=(crate/rel).read_bytes()
        original=src.read_bytes()
        if rel.as_posix()!=task['file']:
            if original!=current:violations.append(f'non-target file changed: {rel}')
            continue
        items=[n for n in walk(parser.parse(current).root_node) if n.type=='function_item'
               and n.child_by_field_name('name').text.decode()==task['name']]
        # Freeze all source except the missing target proof body.
        if len(items)!=1:violations.append('target function missing or ambiguous');continue
        body=items[0].child_by_field_name('body')
        if body is None:violations.append('target body missing');continue
        reference_shell=original[:task['body_start']]+b'{}'+original[task['body_end']:]
        generated_shell=current[:body.start_byte]+b'{}'+current[body.end_byte:]
        if tokens(parser,reference_shell)!=tokens(parser,generated_shell):
            violations.append('source outside target proof body changed')
        proof=b' '.join(tokens(parser,current[body.start_byte:body.end_byte]))
        if re.search(rb'\b(?:admit|assume)\s*\(|external_body|external_fn_specification|verifier\s*::\s*external',proof):
            violations.append('trust bypass in target proof')
    return violations


def run_one(task):
    out=RUN/'01-outputs'/task['id']
    if (out/'result.json').exists():
        return json.loads((out/'result.json').read_text(encoding='utf-8'))
    out.mkdir(parents=True,exist_ok=True)
    folder=CACHE/'tasks'/task['id']
    crate=source_copy(folder)
    path=crate/task['file']
    original=path.read_bytes()
    path.write_bytes(original[:task['body_start']]+MISSING_PROOF+original[task['body_end']:])
    shutil.copy2(path,out/'input.rs')
    dump(out/'task.json',task)
    vercmd=f'{VERUS.as_posix()}/verus.exe --crate-type lib --num-threads 2 --error-format=json {(crate/"src/lib.rs").as_posix()}'
    fvt=out/'fvts.toml'
    fvt.write_text(make_fvt('mathspec',crate,out/'official',crate,vercmd,database=SHARED),encoding='utf-8')
    start=time.perf_counter()
    result=dict(task_id=task['id'],status='running',source_commit=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip())
    dump(out/'started.json',result)
    try:
        code=cli(out/'preprocess',fvt,'preprocess','-F','mathspec','--pool-size','2')
        if code:raise RuntimeError(f'preprocess exit {code}')
        code=cli(out/'prove',fvt,'prove','-F','mathspec','admit','--file',str(path),timeout=14400)
        if (out/'blocked-source-writes.jsonl').exists():
            raise RuntimeError('Source boundary blocked an external Rust source write; inspect evidence')
        shutil.copy2(path,out/'candidate.rs')
        final=verify(out/'final-verification',crate)
        violations=integrity(crate,task)
        result.update(cli_exit=code,verifier_exit=final,integrity_violations=violations,
                      status='success' if final==0 and not violations and code==0 else
                      'invalid_pass' if final==0 and violations else 'tool_error' if code else 'proof_failure')
    except Exception as exc:
        result.update(status='tool_error',error=str(exc))
        if path.exists():shutil.copy2(path,out/'candidate.rs')
    if (out/'blocked-source-writes.jsonl').exists():
        result.update(status='tool_error',infrastructure_kind='external_source_write_blocked')
    usage={'input_tokens':0,'output_tokens':0,'requests':0,'usage_unknown':0,'incomplete_responses':0,'failed_responses':0}
    for p in out.glob('**/*-api/**/*.response.json'):
        data=json.loads(p.read_text(encoding='utf-8'));u=data.get('response',{}).get('usage') or {}
        usage['requests']+=1
        usage['usage_unknown']+=not bool(u)
        usage['input_tokens']+=u.get('input_tokens',0);usage['output_tokens']+=u.get('output_tokens',0)
        usage['incomplete_responses']+=data.get('response',{}).get('status')=='incomplete'
        usage['failed_responses']+=data.get('response',{}).get('status')=='failed'
    usage['usage_unknown']+=len(list(out.glob('**/*-api/**/*.error.json')))
    if result.get('status')=='invalid_pass' and not usage['requests']:
        result.update(status='tool_error',error='Target remained admitted without any model response; inspect discovery and preprocessing logs')
    if result.get('status')=='proof_failure' and (usage['usage_unknown'] or usage['failed_responses']):
        result['status']='api_error'
    result.update(seconds=time.perf_counter()-start,usage=usage)
    dump(out/'result.json',result)
    print(json.dumps(result,ensure_ascii=False),flush=True)
    return result


def batch(wait_for_task_id=None,workers=2):
    frozen=json.loads((STUDY/'01-cases/mathspec-tasks.json').read_text(encoding='utf-8'))['tasks']
    if wait_for_task_id and wait_for_task_id not in {t['id'] for t in frozen}:
        raise ValueError('The task to join must belong to the frozen task set')
    def dispatch(task):
        if task['id']==wait_for_task_id:
            # Join an already running connection check without generating it twice.
            # Its waiting worker reserves the second global model slot.
            result_path=RUN/'01-outputs'/task['id']/'result.json'
            while True:
                if result_path.exists():
                    try:
                        return json.loads(result_path.read_text(encoding='utf-8'))
                    except json.JSONDecodeError:
                        pass
                time.sleep(5)
        return run_one(task)
    results=[]
    consecutive_infrastructure=0
    stop_reason=None
    remaining=iter(frozen)
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futures={pool.submit(dispatch,next(remaining)) for _ in range(workers)}
        while futures:
            done,futures=wait(futures,return_when=FIRST_COMPLETED)
            for f in done:
                result=f.result()
                results.append(result)
                if result.get('infrastructure_kind')=='external_source_write_blocked':
                    stop_reason='External Rust source write was blocked; inspect adapter before continuing'
                if result['status'] in ('tool_error','api_error'):
                    consecutive_infrastructure+=1
                else:
                    consecutive_infrastructure=0
                if consecutive_infrastructure>=3:
                    stop_reason='Three consecutive infrastructure/API errors; repair setup before continuing'
                if stop_reason is None:
                    task=next(remaining,None)
                    if task is not None:futures.add(pool.submit(dispatch,task))
            dump(RUN/'progress.json',dict(frozen_total=len(frozen),completed=len(results),
                  counts={s:sum(r['status']==s for r in results) for s in set(r['status'] for r in results)},
                  results=sorted(results,key=lambda r:r['task_id'])))
    if len(results)==len(frozen):
        dump(RUN/'complete.json',dict(total=len(frozen),results=results))
    else:
        dump(RUN/'infrastructure-stop.json',dict(total=len(frozen),completed=len(results),
            reason=stop_reason))


def main():
    global RUN,CACHE,SHARED
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action',choices=['prepare','shared','run'])
    parser.add_argument('--task-id',help='Debug one frozen target before starting/resuming the complete batch')
    parser.add_argument('--wait-for-task-id',help='Join this already active target while the other model slot starts the batch')
    parser.add_argument('--run',required=True,help='Scaffold-created run ID')
    parser.add_argument('--shared-from',help='Reuse a completed clean shared corpus from this run ID')
    parser.add_argument('--workers',type=int,choices=[1,2],default=2)
    args=parser.parse_args()
    if Path(args.run).name!=args.run:
        raise ValueError('Expected a run ID, not a path')
    RUN=STUDY/'04-results'/args.run
    CACHE=WORKSPACE/'.cache/s008-kverus'/args.run
    SHARED=STUDY/'04-results'/args.shared_from/'shared' if args.shared_from else RUN/'shared'
    environment()
    if args.action=='prepare':prepare()
    elif args.action=='shared':prepare_shared()
    elif args.task_id:
        all_tasks=json.loads((STUDY/'01-cases/mathspec-tasks.json').read_text(encoding='utf-8'))['tasks']
        run_one(next(t for t in all_tasks if t['id']==args.task_id))
    else:batch(args.wait_for_task_id,args.workers)


if __name__=='__main__':
    main()
