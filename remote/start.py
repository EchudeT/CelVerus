"""Start the Linux batch once, under the specified working directory."""
import fcntl
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT=Path(__file__).resolve().parents[1]
DATA=ROOT.parent/"runtime"


def state(phase, **fields):
    p=DATA/"state.json"
    tmp=p.with_suffix(".part")
    tmp.write_text(json.dumps(dict(phase=phase,time=time.time(),**fields)))
    tmp.replace(p)


def main():
    os.umask(0o077)
    DATA.mkdir(exist_ok=True)
    if sys.argv[1:2]==["--worker"]:
        run(sys.argv[2],int(os.environ["CEL_BATCH_LOCK_FD"]))
        return
    mode,request=sys.argv[1:]
    if mode not in ("pending","resume","failed") or len(request)!=32 or not all(c in "0123456789abcdef" for c in request):
        raise SystemExit("invalid start request")
    credentials=json.load(sys.stdin)
    with (DATA/"batch.lock").open("a") as lock:
        try:
            fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        except BlockingIOError:
            print("Batch already active. Progress and comparison remain available.")
            return
        marker=DATA/("launch-"+request)
        if marker.exists():
            print("Launch already submitted:",marker.read_text())
            return
        env=dict(os.environ,CEL_API_BASE=credentials["base"],CEL_API_KEY=credentials["key"],
                 CEL_BATCH_LOCK_FD=str(lock.fileno()),PYTHONUNBUFFERED="1")
        with (DATA/"batch.log").open("ab") as log:
            proc=subprocess.Popen([sys.executable,str(ROOT/"remote/start.py"),"--worker",mode],cwd=DATA,env=env,
                                  stdout=log,stderr=log,stdin=subprocess.DEVNULL,start_new_session=True,
                                  pass_fds=(lock.fileno(),))
        marker.write_text(str(proc.pid))
        print(f"Launch PID {proc.pid}. Log: {DATA}/batch.log")


def run(mode,fd):
    try:
        print(time.strftime("%F %T"),"Starting",mode,ROOT,flush=True)
        (DATA/"pid").write_text(str(os.getpid()))
        state("setup",mode=mode)
        env=dict(os.environ,CEL_RUNTIME=str(DATA),HOME=str(DATA/"home"),TMPDIR=str(DATA/"tmp"),
                 CARGO_HOME=str(DATA/"cargo"),RUSTUP_HOME=str(DATA/"rustup"),PYTHONDONTWRITEBYTECODE="1",
                 NLTK_DATA=str(DATA/"assets/nltk_data"),XDG_CACHE_HOME=str(DATA/"cache"),
                 ANONYMIZED_TELEMETRY="False",TOKENIZERS_PARALLELISM="false",
                 TIKTOKEN_CACHE_DIR=str(DATA/"cache/tiktoken"),RAYON_NUM_THREADS="2",
                 PATH=os.pathsep.join(map(str,[DATA/"venv/bin",DATA/"bin",DATA/"cargo/bin",os.environ["PATH"]])))
        for d in ("home","tmp","cache","assets"):
            (DATA/d).mkdir(exist_ok=True)
        setup_env={k:v for k,v in env.items() if k not in ("CEL_API_BASE","CEL_API_KEY")}
        if not (DATA/"assets/.ready").exists():
            subprocess.run(["tar","-xzf",str(ROOT.parent/"assets.tar.gz"),"-C",str(DATA/"assets")],
                           check=True,env=setup_env,pass_fds=(fd,))
            (DATA/"assets/.ready").touch()
        if not (DATA/"setup.ready").exists():
            subprocess.run(["bash",str(ROOT/"remote/setup.sh")],cwd=DATA,check=True,env=setup_env,pass_fds=(fd,))
            (DATA/"setup.ready").touch()
        state("batch",mode=mode)
        subprocess.run([DATA/"venv/bin/python",ROOT/"remote/batch.py",mode],cwd=DATA,check=True,env=env,pass_fds=(fd,))
        state("finished",mode=mode)
    except Exception as exc:
        state("stopped",mode=mode,error=f"{exc}; see {DATA}/batch.log")
        raise


if __name__=="__main__":
    main()
