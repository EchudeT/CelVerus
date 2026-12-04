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


def main():
    os.umask(0o077)
    DATA.mkdir(exist_ok=True)
    if sys.argv[1:]==["--worker"]:
        run()
        return
    credentials=json.load(sys.stdin)
    env=dict(os.environ,CEL_API_BASE=credentials["base"],CEL_API_KEY=credentials["key"],PYTHONUNBUFFERED="1")
    with (DATA/"batch.log").open("ab") as log:
        proc=subprocess.Popen([sys.executable,__file__,"--worker"],cwd=DATA,env=env,
                              stdout=log,stderr=log,stdin=subprocess.DEVNULL,start_new_session=True)
    print(f"Launch PID {proc.pid}. Log: {DATA}/batch.log")


def run():
    with (DATA/"batch.lock").open("a") as lock:
        try:
            fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        except BlockingIOError:
            print("Batch already running.")
            return
        print(time.strftime("%F %T"),"Starting",ROOT,flush=True)
        (DATA/"pid").write_text(str(os.getpid()))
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
            subprocess.run(["tar","-xzf",str(ROOT.parent/"assets.tar.gz"),"-C",str(DATA/"assets")],check=True,env=setup_env)
            (DATA/"assets/.ready").touch()
        subprocess.run(["bash",str(ROOT/"remote/setup.sh")],cwd=DATA,check=True,env=setup_env)
        subprocess.run([DATA/"venv/bin/python",ROOT/"remote/batch.py"],cwd=DATA,check=True,env=env)


if __name__=="__main__":
    main()
