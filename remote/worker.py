"""One generation arm on one masked target; all verdicts use the pristine crate."""
import json
import os
import re
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import time
from types import SimpleNamespace

from common import CAP, DATA, MODEL, ROOT, CapReached, Meter, changed_body, locate, paths, verify, verify_args, write


def contract_source(parser,raw):
    """Retain contracts and spec definitions at original byte offsets for search and prompts."""
    data=bytearray(raw)
    def blank(lo,hi):
        data[lo:hi]=re.sub(rb"[^\r\n]",b" ",raw[lo:hi])
    def visit(n):
        if n.type in ("line_comment","block_comment"):
            blank(n.start_byte,n.end_byte)
            return
        if n.type=="function_item":
            body=n.child_by_field_name("body")
            if body:
                head=re.sub(rb"//[^\n]*|/\*.*?\*/",b" ",raw[n.start_byte:body.start_byte],flags=re.S)
                if not re.search(rb"\bspec\s+fn\b",head):
                    blank(body.start_byte+1,body.end_byte-1)
                    for child in n.named_children:
                        if child!=body:
                            visit(child)
                    return
        for child in n.named_children:
            visit(child)
    visit(parser.parse(raw).root_node)
    return bytes(data)


def ours(task, bench, crate, masked, submit, meter, deadline):
    from repository_derivation_trial import Catalog, Repository
    from path_induction import rep
    from synthesis import solve
    parser=rep.syntax()
    # rustc emits one empty make rule for each input, including nested modules.
    depfile=crate/"active.d"
    discovery=verify(bench,crate,["--no-verify","--compile","--emit=dep-info=active.d"])
    if discovery.returncode:
        raise RuntimeError("Cannot enumerate active crate sources: "+discovery.stderr[-700:])
    active={line[:-1].replace("\\ "," ").replace("\\","/") for line in depfile.read_text(encoding="utf8").splitlines()
            if line.startswith(("src/","src\\")) and line.endswith(".rs:")}
    if task["file"] not in active:
        raise RuntimeError("Target missing from compiler inputs: "+task["file"])
    modules={name:contract_source(parser,(crate/name).read_bytes()) for name in sorted(active)}
    base,bundle = paths(bench)
    library = bundle/"vstd" if bench=="mathspec" else base.parent/"tools/verus/source/vstd"
    catalog=Catalog.from_sources(modules,library,repo=bench)
    repo=Repository(catalog)
    decl=catalog.target_by_pos[task["file"],task["line"],task["name"]]
    src=crate/task["file"]
    scope=["--verify-only-module","::".join(decl.module)] if decl.module else ["--verify-root"]
    def probe(source):
        start=time.monotonic()
        src.write_bytes(source)
        try:
            q=verify(bench,crate,[*scope,"--verify-function","*"+decl.name,
                                  "--multiple-errors","6","--error-format=json"])
            return dict(diagnostic(q),seconds=time.monotonic()-start)
        finally:
            src.write_bytes(masked)
    solve(repo,decl,masked,probe,submit,meter,deadline,Path.cwd())


def diagnostic(q):
    errors=[]
    for line in q.stderr.splitlines():
        if line.startswith("{"):
            d=json.loads(line)
            if d.get("level")=="error" and not d["message"].startswith("aborting"):
                spans=[(s["file_name"],s["line_start"],[v["text"].strip() for v in s["text"]])
                       for s in d.get("spans",[]) if s["is_primary"]]
                errors.append(dict(message=d["message"],spans=spans))
    verified=q.returncode==0 and bool(re.search(r"\b[1-9]\d* verified, 0 errors",q.stdout))
    if not verified and not errors and not re.search(r"\d+ verified, \d+ errors",q.stdout):
        if "bitvector_to_air.rs" not in q.stderr:
            raise RuntimeError("Verifier did not return a verdict: "+q.stderr[-700:])
    return dict(verified=verified,errors=errors,summary=q.stdout.strip(),seconds=0)


def kverus(task,bench,crate,src,meter):
    from runpy import run_path
    system=DATA/"KVerus"
    sys.path.insert(0,str(system))
    from src.llm.llm import OpenAIClient
    from src.llm.rag import RAGRetriever
    retrieve=RAGRetriever.retrieve
    def with_local_paths(self,*args,**kwargs):
        entries=retrieve(self,*args,**kwargs)
        for entry in entries:
            location=entry.location.replace(chr(92),"/")
            if "/verus-0.2026.05.17/vstd/" in location:
                entry.location=str(DATA/"verus-x86-linux/vstd"/location.split("/verus-0.2026.05.17/vstd/",1)[1])
        return entries
    RAGRetriever.retrieve=with_local_paths
    def query(self,messages,return_tokens=False):
        a=meter.call(self.model,messages,8000,"low",150)
        u=a["usage"]
        return (a["text"],u["input_tokens"],u["output_tokens"]) if return_tokens else a["text"]
    OpenAIClient.query_with_messages=query
    home=Path.cwd()
    boundary=run_path(str(ROOT/"04-baseline/kverus/source_boundary.py"))
    boundary["install_source_boundary"]([home],home/"blocked-writes.jsonl")
    bundle=paths(bench)[1]
    import tomlkit
    cfg=dict(comprehender=dict(embedding_llm="embedding_llm",retrieve_top_k=10),
             refiner=dict(refine_llm="cloud_llm",refinement_rounds=10,validate_code=False,enable_report=False),
             llm=dict(default_llm="cloud_llm",validate_llm=False,enable_log=True,
                      cloud_llm=dict(llm_type="openai",model=MODEL,base_url="http://127.0.0.1",api_key="adapter",
                                     max_tokens=8000,temperature=.5,timeout=150,retry_times=1,is_stream=True),
                      embedding_llm=dict(llm_type="ollama",host="127.0.0.1",port=int(os.environ["CEL_EMBED_PORT"]),
                                         model="nomic-embed-text",max_tokens=8192,timeout=90,retry_times=2)),
             paths=dict(verus_dir=str(bundle),verus_processor=str(DATA/"bin/PromeX-Verus")))
    (home/"config.toml").write_text(tomlkit.dumps(cfg))
    cmd=shlex.join([str(bundle/"verus"),*verify_args(bench),"--error-format=json","src/lib.rs"])
    fvt={bench:dict(language="rust",fvt_tool="verus",crate_path=str(crate),output_path=str(home/"official"),
                    database_path=str(DATA/"assets/shared"),document_paths=[],level="function",
                    verify_base_path=str(crate),verify_cmd=cmd)}
    (home/"fvts.toml").write_text(tomlkit.dumps(fvt))
    from src.preprocessor.ast import ASTPreprocessor
    ASTPreprocessor.POOL_SIZE=2
    graph=home/"caller.json"
    subprocess.run([DATA/"bin/PromeX-Verus","call","-c",crate,"-i",src,"-o",graph],check=True)
    raw=src.read_bytes()
    target=locate(raw,task)
    offset=target.start_byte+target.text.index(b"admit")
    loc=f"{src}:{1+raw[:offset].count(bytes([10]))}:{offset-raw.rfind(bytes([10]),0,offset)}"
    edge=json.loads(graph.read_text()).get(loc,{})
    if edge.get("calleeName")!="admit" or edge["callerName"].split("::")[-1]!=task["name"]:
        raise RuntimeError("PromeX could not resolve the erased target")
    (home/"logs").mkdir(exist_ok=True)
    sys.argv=["KVerus.py","--config","config.toml","-F","fvts.toml","prove","-F",bench,
              "admit","--file",str(src),"--caller",edge["callerName"]]
    try:
        run_path(str(system/"KVerus.py"),run_name="__main__")
    except SystemExit as exc:
        if exc.code not in (0,None):
            raise RuntimeError(f"KVerus CLI exit {exc.code}") from exc


def verusage(task,bench,crate,src,meter):
    home=Path.cwd()
    system=DATA/"VeruSAGE/verusage"
    sys.path.insert(0,str(system))
    import global_config, infer, main, veval
    baseline=src.read_bytes()
    hole=locate(baseline,task)
    # VEval supplies a temporary single module. Transplant just its target and
    # return diagnostics from the real crate in the original module coordinates.
    def native_run(cmd,**kw):
        tmp=next(Path(arg) for arg in cmd[1:] if arg and Path(arg).is_file())
        candidate=tmp.read_bytes()
        try:
            body=changed_body(candidate,task,baseline)
        except ValueError:
            body=None
        if body is None:
            return subprocess.CompletedProcess(cmd,1,'','error: target proof could not be extracted')
        src.write_bytes(baseline[:hole.start_byte]+body+baseline[hole.end_byte:])
        try:
            extra=["--output-json","--error-format=json"] if "--output-json" in cmd else []
            if "--multiple-errors" in cmd:
                idx=cmd.index("--multiple-errors")
                extra.extend(cmd[idx:idx+2])
            q=verify(bench,crate,extra,timeout=kw.get("timeout",90))
            q.stderr=q.stderr.replace('"file_name":"'+task["file"]+'"','"file_name":"'+str(tmp)+'"')
            return q
        finally:
            src.write_bytes(baseline)
    veval.subprocess=SimpleNamespace(run=native_run,TimeoutExpired=subprocess.TimeoutExpired)
    def create(**req):
        if req["model"]!=MODEL or req.get("n",1)!=1:
            raise RuntimeError("unexpected VeruSAGE request")
        a=meter.call(MODEL,req["messages"],8000,"low",150)
        u=a["usage"]
        return SimpleNamespace(choices=[SimpleNamespace(message=SimpleNamespace(content=a["text"]),
                               finish_reason="stop" if a["status"]=="completed" else "length")],
                               usage=SimpleNamespace(prompt_tokens=u["input_tokens"],completion_tokens=u["output_tokens"]))
    class LLM(infer.LLM):
        def __init__(self,config,logger):
            self.config,self.logger=config,logger
            self.client=[SimpleNamespace(chat=SimpleNamespace(completions=SimpleNamespace(create=create)))]
            self.client_id=0
    global_config.LLM=LLM
    config=home/"agent.json"
    write(config,dict(aoai_debug_model=MODEL,aoai_generation_model=MODEL,max_token=8000,
                      verus_path=str(paths(bench)[1]/"verus"),debug_max_attempt=3,debug_temp=1))
    sys.argv=["main.py","--config",str(config),"--mode","agent","--input",str(src),"--output",str(home/"candidate.rs"),
              "--outdir",str(home),"--repair","20","--func_name",task["name"]]
    try:
        main.main()
    except SystemExit as exc:
        if exc.code not in (0,233,None):
            raise


def job(arm,bench,index,home):
    os.chdir(home)
    task=json.loads((ROOT/"panels"/(bench+".json")).read_text())[index]
    base,bundle=paths(bench)
    os.environ.update(RUSTUP_TOOLCHAIN="1.95.0" if bench=="mathspec" else "1.91.0",
                      VERUS_Z3_PATH=str(bundle/"z3"))
    crate=home/"crate"
    shutil.copytree(base/"src",crate/"src")
    deps='vstd={path='+json.dumps(str(bundle/"vstd"))+'}'
    if bench=="cortenmm":
        deps='vstd={path='+json.dumps(str(DATA/"vostd/tools/verus/source/vstd"))+'}\nvstd_extra={path='+json.dumps(str(DATA/"vostd/vstd_extra"))+'}'
    (crate/"Cargo.toml").write_text('[workspace]\n[package]\nname="bench"\nversion="0.1.0"\nedition="2021"\n[dependencies]\n'+deps+'\n')
    src=crate/task["file"]
    raw=src.read_bytes()
    pos=locate(raw,task)
    before,after=raw[:pos.start_byte],raw[pos.end_byte:]
    masked=before+(b"{\n    admit();\n}" if arm=="kverus" else b"{}")+after
    src.write_bytes(masked)
    meter=Meter(home)
    def submit(body):
        from contract_repair_dialogue import FORBIDDEN
        if not body or FORBIDDEN.search(body.decode()):
            return dict(passed=False,errors=["forbidden or absent proof"])
        # Replay in a separate pristine source tree regardless of other agent edits.
        replay=home/"replay"
        if not replay.exists():
            shutil.copytree(base/"src",replay/"src")
        dest=replay/task["file"]
        dest.write_bytes(before+body+after)
        if changed_body(dest.read_bytes(),task)!=body:
            return dict(passed=False,errors=["target boundary mismatch"])
        q=verify(bench,replay,["--error-format=json"])
        native=diagnostic(q)
        ok=native["verified"]
        errors=[d["message"]+" | "+" ".join(l for _,_,lines in d["spans"] for l in lines)[:300]
                for d in native["errors"]]
        if ok:
            (home/"proved.rs").write_bytes(body)
            write(home/"verified.json",dict(task=task["id"],summary=q.stdout.strip()))
        return dict(passed=ok,errors=errors[:5] or [q.stderr[-600:]],details=native["errors"])
    try:
        if arm=="ours":
            ours(task,bench,crate,masked,submit,meter,time.monotonic()+1800)
            if (home/"verified.json").exists():
                from provenance import counts
                origin=json.loads((home/"route.json").read_bytes())
                write(home/"provenance.json",dict(**origin,**counts((home/"seed.rs").read_bytes(),
                                                                    (home/"proved.rs").read_bytes())))
        elif arm=="kverus":
            kverus(task,bench,crate,src,meter)
            submit(changed_body(src.read_bytes(),task,masked))
        else:
            verusage(task,bench,crate,src,meter)
            cand=home/"candidate.rs"
            if cand.exists():
                submit(changed_body(cand.read_bytes(),task,masked))
    except CapReached:
        return "budget"
    return "finished"


if __name__=="__main__":
    arm,bench,i,folder=sys.argv[1:]
    write(Path(folder)/"stop.json",dict(reason=job(arm,bench,int(i),Path(folder))))
