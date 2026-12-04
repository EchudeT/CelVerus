"""Sequential tasks with a process-tree timeout and durable per-target receipts."""
from collections import Counter
from contextlib import contextmanager
import json
import os
from pathlib import Path
import signal
import socket
import subprocess
import sys
import time
from urllib.request import urlopen

from common import DATA, ROOT, SEC, locate, paths, verify, write


@contextmanager
def embedding():
    with socket.socket() as s:
        s.bind(("127.0.0.1",0))
        port=s.getsockname()[1]
    env=dict(os.environ)
    env.pop("CEL_API_KEY",None)
    with (DATA/"embedding.log").open("ab") as log:
        p=subprocess.Popen([sys.executable,ROOT/"04-baseline/kverus/embedding_service.py",
                            "--port",str(port),"--model-dir",DATA/"assets/nomic"],env=env,stdout=log,stderr=log)
        try:
            for _ in range(120):
                if p.poll() is not None:
                    raise RuntimeError("embedding startup failed; see embedding.log")
                try:
                    with urlopen(f"http://127.0.0.1:{port}",timeout=1):
                        break
                except OSError:
                    time.sleep(1)
            else:
                raise TimeoutError("embedding startup")
            os.environ["CEL_EMBED_PORT"]=str(port)
            yield
        finally:
            p.terminate()
            p.wait()


def invoke(arm,bench,i,task):
    import shutil
    folder=DATA/"results"/bench/arm/f"{i:03}"
    folder.mkdir(parents=True,exist_ok=True)
    dest=folder/"result.json"
    if dest.exists():
        return json.loads(dest.read_text())
    # Preserve partial tasks and their reserved charges for inspection.
    if (folder/"worker.log").exists():
        raise RuntimeError(f"interrupted task, inspect {folder} before restarting")
    start=time.monotonic()
    with (folder/"worker.log").open("wb") as log:
        p=subprocess.Popen([sys.executable,ROOT/"remote/worker.py",arm,bench,str(i),folder],cwd=folder,
                           stdout=log,stderr=log,start_new_session=True)
        try:
            code=p.wait(timeout=SEC)
        except subprocess.TimeoutExpired:
            os.killpg(p.pid,signal.SIGKILL)
            p.wait()
            code=124
    seconds=time.monotonic()-start
    if code not in (0,124):
        raise RuntimeError(f"{bench}/{arm}/{i} infrastructure exit {code}; {folder}/worker.log")
    calls=json.loads((folder/"usage.json").read_text()) if (folder/"usage.json").exists() else []
    reserved=sum(c.get("microdollars",c["reserved"]) for c in calls)
    reason=json.loads((folder/"stop.json").read_text())["reason"] if code==0 else "deadline"
    result=dict(task=task["id"],arm=arm,benchmark=bench,seconds=round(seconds,3),stop=reason,
                passed=(folder/"verified.json").exists() and code==0 and seconds<=SEC and reserved<=100000,
                requests=len(calls),input=sum(c.get("input",0) for c in calls),output=sum(c.get("output",0) for c in calls),
                cached=sum(c.get("cached",0) for c in calls),missing_usage=sum("input" not in c for c in calls),
                usd=round(sum(c.get("microdollars",0) for c in calls)/1e6,8),charged_or_reserved_usd=reserved/1e6)
    if i == 0 and not result["passed"] and not any("input" in c for c in calls):
        raise RuntimeError(f"{bench}/{arm} smoke test yielded no proof or model receipt; see {folder}")
    write(dest,result)
    # Only transient source copies from this task are disposable.
    for name in ("crate","replay"):
        if (folder/name).is_dir():
            shutil.rmtree(folder/name)
    return result


def main():
    shared=DATA/"assets/shared"
    write(shared/"comprehender/lemmas/documents.json",[str(shared/"preprocessor/info.json")])
    panels={b:json.loads((ROOT/"panels"/(b+".json")).read_text()) for b in ("mathspec","cortenmm")}
    for b,tasks in panels.items():
        base,bundle=paths(b)
        os.environ["RUSTUP_TOOLCHAIN"]="1.95.0" if b=="mathspec" else "1.91.0"
        q=verify(b,base)
        if q.returncode or "verified, 0 errors" not in q.stdout:
            raise RuntimeError(f"{b} original crate preflight: {q.stdout[-700:]} {q.stderr[-2400:]}")
        for t in tasks:
            locate((base/t["file"]).read_bytes(),t)
    with embedding():
        # Each of the six first runs is retained as its scored task.
        jobs=[(a,b,i,t) for stage in (0,1) for b,tasks in panels.items()
              for i,t in enumerate(tasks) if (i!=0)==stage for a in ("ours","kverus","verusage")]
        completed=Counter()
        passed=Counter()
        for a,b,i,t in jobs:
            row=invoke(a,b,i,t)
            completed[b,a]+=1
            passed[b,a]+=row["passed"]
            print(f"{b} {a} completed={completed[b,a]}/{len(panels[b])} passed={passed[b,a]} "
                  f"task={i} status={row['stop']} usd={row['usd']:.6f}",flush=True)
    print("All 654 arm/task runs completed.",flush=True)


if __name__=="__main__":
    main()
