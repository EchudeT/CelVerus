"""Start the Linux batch once, under the specified working directory."""
from environment import prepare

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
        base,env=prepare(ROOT,DATA,fd)
        state("batch",mode=mode)
        subprocess.run([base/"venv/bin/python",ROOT/"remote/batch.py",mode],cwd=DATA,check=True,env=env,pass_fds=(fd,))
        state("finished",mode=mode)
    except Exception as exc:
        state("stopped",mode=mode,error=f"{exc}; see {DATA}/batch.log")
        raise


if __name__=="__main__":
    main()
