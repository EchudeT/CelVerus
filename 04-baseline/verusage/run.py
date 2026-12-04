"""Run the released single-file VeruSAGE agent or check its local environment."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
from time import monotonic
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
VENDOR = ROOT/"90-resources/vendor"
BENCH = ROOT/"90-resources/benchmarks/verusage"
AGENT = HERE/"upstream/verusage"
MODEL = "gpt-6.1-terra"
sys.path[:0] = [str(AGENT), str(VENDOR/"python/verusage-deps"),
                 str(VENDOR/"python/kverus/Lib/site-packages")]


class BudgetExpired(BaseException):
    pass


def verifier(release, staged=None):
    import veval
    import lynette
    import utils
    if staged is not None:
        sysroot = staged
        bundle = staged/"bin"
    else:
        version = json.loads((release/"version.json").read_text(encoding="utf8"))["verus"]
        sysroot = VENDOR/"rustup/toolchains"/version["toolchain"]
        from shutil import copytree
        bundle = ROOT.parents[1]/".cache"/("verusage-"+version["version"])
        if not (bundle/"rust_verify.exe").exists():
            copytree(release,bundle,dirs_exist_ok=True)
    exe = bundle/"verus.exe"
    binary = VENDOR/"lynette/lynette.exe"
    os.environ.update(VERUS_ROOT=str(bundle), VERUS_Z3_PATH=str(bundle/"z3.exe"),
                      PATH=str(sysroot/"bin")+os.pathsep+os.environ["PATH"],
                      PYTHONUTF8="1")
    def run(args, **kwargs):
        if Path(args[0])==exe:
            args=[str(bundle/"rust_verify.exe"),"--sysroot",str(sysroot),*args[1:]]
        elif Path(args[0]).stem=="cargo" and "--" in args:
            args=[str(binary),*args[args.index("--")+1:]]
        return subprocess.run(args,**kwargs)
    veval.subprocess = SimpleNamespace(run=run, TimeoutExpired=subprocess.TimeoutExpired)
    # utils also invokes Lynette directly via Cargo.
    class Commands:
        def __getattr__(self,name):
            return getattr(subprocess,name)
    commands=Commands()
    commands.run=run
    utils.subprocess=commands
    lynette.lynette.meta_command=[str(binary)]
    veval.verus.set_verus_path(str(exe))
    return exe


def check():
    import veval
    from repair_runner import RepairRunner
    ids=(BENCH/"official-sample-100.txt").read_text(encoding="utf8").splitlines()
    base=BENCH/"upstream/benchmarks/VeruSAGE-Bench"
    inputs={p.stem for p in (base/"tasks").glob("*.rs")}
    if len(inputs)!=849 or len(set(ids))!=100 or set(ids)-inputs:
        raise RuntimeError("Official input inventory incomplete")
    key="AL__a_submap_of_a_finite_map_is_finite"
    ref=base/"source-projects/anvil-library/verified/vstd_exd/map_lib"/(key[4:]+".rs")
    summary={}
    for label,path in [("masked",base/"tasks"/(key+".rs")),("author_reference",ref)]:
        v=veval.VEval(path.read_text(encoding="utf8"))
        score=v.eval_and_get_score()
        summary[label]=dict(verified=score.verified,errors=score.errors,compilation_error=score.compilation_error)
        if score.compilation_error or score.is_correct()!=(label=="author_reference"):
            raise RuntimeError(f"{label}: {summary[label]} {v.rustc_out[:900]}")
    print(json.dumps(dict(task=key,inputs=len(inputs),official_subset=len(ids),
                          agent=RepairRunner.__name__,results=summary),indent=2))


def run_agent(source,folder,exe,*,chat_create=None):
    import infer
    import main as upstream
    api_file=ROOT.parents[1]/"tools/model-api/run.py"
    spec=importlib.util.spec_from_file_location("verusage_workspace_api",api_file)
    api=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(api)
    folder.mkdir(parents=True,exist_ok=False)
    started=monotonic()
    requests=0
    def create(**req):
        nonlocal requests
        if req["model"]!=MODEL or req.get("n",1)!=1:
            raise ValueError("Unexpected model or response count")
        if requests>=11 or monotonic()-started>=3600:
            raise BudgetExpired()
        requests+=1
        receipt=folder/f"request-{requests:02}.json"
        row=dict(model=MODEL,effort="low",input=req["messages"],attempts=[])
        for _ in range(3):
            left=int(3600-(monotonic()-started))
            if left<=0:
                raise BudgetExpired()
            try:
                ans=api.call(MODEL,req["messages"],None,"low",min(80,left))
            except (RuntimeError,OSError) as exc:
                row["attempts"].append(dict(error=type(exc).__name__))
                receipt.write_text(json.dumps(row,ensure_ascii=False),encoding="utf8")
                continue
            row["attempts"].append(ans)
            receipt.write_text(json.dumps(row,ensure_ascii=False),encoding="utf8")
            if ans["returned_model"]!=MODEL or ans["status"] not in ("completed","incomplete"):
                raise RuntimeError("Unexpected provider response")
            usage=ans["usage"]
            choice=SimpleNamespace(message=SimpleNamespace(content=ans["text"]),
                                   finish_reason="stop" if ans["status"]=="completed" else "length")
            return SimpleNamespace(choices=[choice],usage=SimpleNamespace(prompt_tokens=usage["input_tokens"],
                                                   completion_tokens=usage["output_tokens"]))
        raise BudgetExpired()
    class WorkspaceLLM(infer.LLM):
        def __init__(self,config,logger):
            self.config,self.logger=config,logger
            self.client=[SimpleNamespace(chat=SimpleNamespace(completions=SimpleNamespace(create=chat_create or create)))]
            self.client_id=0
    import global_config
    global_config.LLM=WorkspaceLLM
    config=folder/"config.json"
    config.write_text(json.dumps(dict(aoai_debug_model=MODEL,aoai_generation_model=MODEL,
                      max_token=8192,verus_path=str(exe),debug_max_attempt=3,debug_temp=1)),encoding="utf8")
    os.chdir(folder)
    sys.argv=[str(AGENT/"main.py"),"--config",str(config),"--mode","agent","--input",str(source),
              "--output",str(folder/"candidate.rs"),"--outdir",str(folder),"--repair","20"]
    try:
        upstream.main()
    except BudgetExpired:
        raise SystemExit(86)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--release",type=Path,default=VENDOR/"verus-0.2026.05.17")
    parser.add_argument("--check",action="store_true")
    parser.add_argument("--input",type=Path)
    parser.add_argument("--out",type=Path)
    args=parser.parse_args()
    if args.input and args.out and os.environ.get("VERUSAGE_BOUNDED_CHILD")!="1":
        import psutil
        proc=subprocess.Popen([sys.executable,"-B",str(Path(__file__).resolve()),*sys.argv[1:]],
                              env=dict(os.environ,VERUSAGE_BOUNDED_CHILD="1",PYTHONUTF8="1"))
        try:
            raise SystemExit(proc.wait(timeout=3600))
        except subprocess.TimeoutExpired:
            for child in reversed(psutil.Process(proc.pid).children(recursive=True)):
                try:
                    child.kill()
                except psutil.NoSuchProcess:
                    pass
            proc.kill()
            proc.wait()
            raise SystemExit(86)
    exe=verifier(args.release.resolve())
    if args.check:
        import tempfile
        from contextlib import chdir
        with tempfile.TemporaryDirectory(dir=ROOT.parents[1]/".cache") as tmp, chdir(tmp):
            check()
    elif args.input and args.out:
        run_agent(args.input.resolve(),args.out.resolve(),exe)
    else:
        parser.error("use --check or supply --input and --out")


