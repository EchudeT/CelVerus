"""Sequential tasks with a process-tree timeout and durable per-target receipts."""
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

from common import DATA, ROOT, SEC, paths, verify, write
from report import ARMS, failures, panels, print_errors, progress, read, retryable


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


def account(attempt, elapsed, code, failure=None):
    """Seal a single attempt, including any reserved request without a receipt."""
    usage=read(attempt/"usage.json",[])
    charged=sum(c.get("microdollars",0) for c in usage)
    reserved=sum(c.get("microdollars",c["reserved"]) for c in usage)
    result=dict(seconds=elapsed,exit=code,requests=len(usage),usd=charged/1e6,
                charged_or_reserved_usd=reserved/1e6,input=sum(c.get("input",0) for c in usage),
                output=sum(c.get("output",0) for c in usage),cached=sum(c.get("cached",0) for c in usage),
                missing_usage=sum("input" not in c for c in usage),passed=False)
    stop=read(attempt/"stop.json",{}).get("reason")
    if failure or (code not in (0,124)) or (code==0 and not stop):
        result.update(stop="error",reason=failure or f"worker exit {code}: {tail(attempt/'worker.log')}")
    elif code==124:
        result["stop"]="deadline"
    else:
        result.update(stop=stop,passed=(attempt/"verified.json").exists())
        if not result["passed"] and usage and "input" not in usage[-1]:
            result.update(stop="error",reason="last model request ended without a usage receipt")
    result["log"]=str(attempt/"worker.log")
    if result["passed"] and (attempt/"provenance.json").exists():
        result["provenance"]=read(attempt/"provenance.json")
    write(attempt/"attempt.json",result)
    return result


def tail(path):
    if not path.is_file():
        return "no worker log"
    with path.open("rb") as f:
        f.seek(max(0,path.stat().st_size-2048))
        lines=f.read().decode(errors="replace").strip().splitlines()
    value=lines[-1][-400:] if lines else "empty worker log"
    secret=os.environ.get("CEL_API_KEY")
    return value.replace(secret,"[redacted]") if secret else value


def aggregate(records, arm, bench, task):
    latest=records[-1]
    row=dict(task=task["id"],arm=arm,benchmark=bench,stop=latest["stop"],log=latest["log"],attempts=len(records))
    if "reason" in latest:
        row["reason"]=latest["reason"]
    for key in ("seconds","requests","usd","charged_or_reserved_usd","input","output","cached","missing_usage"):
        row[key]=round(sum(r.get(key,0) for r in records),8)
    row["passed"]=bool(latest["passed"] and row["seconds"]<=SEC and row["charged_or_reserved_usd"]<=0.10000000001)
    if row["passed"] and "provenance" in latest:
        row["provenance"]=latest["provenance"]
    return row


def prior_attempts(folder):
    attempts=sorted(folder.glob("try-[0-9][0-9][0-9][0-9]"))
    if (folder/"worker.log").exists():
        attempts.insert(0,folder)
    records=[]
    for attempt in attempts:
        record=read(attempt/"attempt.json")
        if record is None:
            # A controller interruption can happen after the worker saved its verdict.
            started=read(attempt/"started.json",{})
            start=started.get("start", (attempt/"worker.log").stat().st_mtime if (attempt/"worker.log").exists() else time.time())
            stop=attempt/"stop.json"
            last=stop.stat().st_mtime if stop.exists() else max(
                (p.stat().st_mtime for p in attempt.glob("*") if p.is_file()),default=start)
            seconds=min(started.get("remaining",SEC),max(0,last-start)+(0 if stop.exists() else 10))
            record=account(attempt,seconds,0 if stop.exists() else None,None if stop.exists() else "worker interrupted")
        records.append(record)
    return records


def invoke(arm,bench,i,task,mode):
    folder=DATA/"results"/bench/arm/f"{i:03}"
    dest=folder/"result.json"
    prior=read(dest)
    if prior and (prior.get("stop")!="error" or mode=="pending" or not retryable(prior)):
        return prior
    if mode=="failed" and not folder.exists():
        return None
    folder.mkdir(parents=True,exist_ok=True)
    records=prior_attempts(folder)
    if records:
        recovered=aggregate(records,arm,bench,task)
        write(dest,recovered)
        if recovered["stop"]!="error" or mode=="pending" or not retryable(recovered):
            return recovered
    elif mode=="failed":
        return None
    elapsed=sum(r["seconds"] for r in records)
    spent=sum(r["charged_or_reserved_usd"] for r in records)*1e6
    attempt=folder/f"try-{len(records)+1:04d}"
    attempt.mkdir()
    start=time.monotonic()
    now=time.time()
    remaining=SEC-elapsed
    write(attempt/"started.json",dict(start=now,remaining=remaining))
    write(DATA/"current.json",dict(task=task["id"],arm=arm,benchmark=bench,start=now,attempt=len(records)+1))
    error=None
    code=None
    env=dict(os.environ,CEL_PRIOR_MICRODOLLARS=str(spent))
    try:
        with (attempt/"worker.log").open("wb") as log:
            p=subprocess.Popen([sys.executable,ROOT/"remote/worker.py",arm,bench,str(i),attempt],cwd=attempt,
                               stdout=log,stderr=log,start_new_session=True,env=env,
                               pass_fds=lock_fds())
            try:
                while True:
                    left=remaining-(time.monotonic()-start)
                    if left<=0:
                        code=124
                        break
                    try:
                        code=p.wait(timeout=min(10,left))
                        break
                    except subprocess.TimeoutExpired:
                        (attempt/"heartbeat").touch()
            finally:
                if p.poll() is None:
                    os.killpg(p.pid,signal.SIGKILL)
                    p.wait()
    except (OSError,subprocess.SubprocessError) as exc:
        error=f"{type(exc).__name__}: {exc}"
    latest=account(attempt,time.monotonic()-start,code,error)
    if i==0 and latest["stop"]=="finished" and not latest["passed"] and not latest["requests"]:
        latest.update(stop="error",reason="initial smoke task ended without a proof or model request")
        write(attempt/"attempt.json",latest)
    result=aggregate([*records,latest],arm,bench,task)
    write(dest,result)
    write(DATA/"current.json",{})
    if latest["stop"]!="error":
        import shutil
        for name in ("crate","replay"):
            if (attempt/name).is_dir():
                shutil.rmtree(attempt/name,ignore_errors=True)
    return result


def lock_fds():
    value=os.environ.get("CEL_BATCH_LOCK_FD")
    return (int(value),) if value else ()


def main(mode):
    shared=DATA/"assets/shared"
    write(shared/"comprehender/lemmas/documents.json",[str(shared/"preprocessor/info.json")])
    roster=panels()
    for b in roster:
        base,_=paths(b)
        os.environ["RUSTUP_TOOLCHAIN"]="1.95.0" if b=="mathspec" else "1.91.0"
        q=verify(b,base)
        if q.returncode or "verified, 0 errors" not in q.stdout:
            raise RuntimeError(f"{b} original crate preflight: {q.stdout[-700:]} {q.stderr[-2400:]}")
    with embedding():
        jobs=[(a,b,i,t) for stage in (0,1) for b,tasks in roster.items()
              for i,t in enumerate(tasks) if (i!=0)==stage for a in ARMS]
        for arm,b,i,t in jobs:
            try:
                row=invoke(arm,b,i,t,mode)
            except (ValueError,KeyError,TypeError,OSError) as exc:
                # Preserve damaged inputs/ledgers and avoid issuing an unmetered retry.
                folder=DATA/"results"/b/arm/f"{i:03}"
                folder.mkdir(parents=True,exist_ok=True)
                row=dict(task=t["id"],arm=arm,benchmark=b,passed=False,stop="error",
                         reason=f"receipt or filesystem error: {type(exc).__name__}: {exc}",
                         log=str(folder),seconds=0,requests=0,input=0,output=0,cached=0,
                         missing_usage=1,usd=0,charged_or_reserved_usd=0.1)
                write(folder/"result.json",row)
                write(DATA/"current.json",{})
            if row is not None:
                print(f"{b} {arm} task={i} stop={row['stop']} passed={int(row['passed'])} usd={row['usd']:.6f}",flush=True)
    errors=failures()
    write(DATA/"failed-tasks.json",errors)
    print_errors()
    progress()
    print("Queue finished. Exception list:",DATA/"failed-tasks.json",flush=True)


if __name__=="__main__":
    main(sys.argv[1] if len(sys.argv)>1 else "pending")
