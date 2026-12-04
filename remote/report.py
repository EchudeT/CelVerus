"""Read durable task receipts. Safe to run while a batch is writing results."""
import argparse
import json
import os
from pathlib import Path
import time

ROOT=Path(__file__).resolve().parents[1]
DATA=Path(os.environ.get("CEL_RUNTIME",ROOT.parent/"runtime")).resolve()
ARMS=("ours","kverus","verusage")
BENCHES=("mathspec","cortenmm")


def read(path, default=None):
    try:
        return json.loads(path.read_text(encoding="utf8"))
    except FileNotFoundError:
        return default


def panels():
    return {b:read(ROOT/"panels"/(b+".json")) for b in BENCHES}


def receipts(b,arm):
    rows={}
    for f in sorted((DATA/"results"/b/arm).glob("*/result.json")):
        row=read(f)
        rows[int(f.parent.name)]=row
    return rows


def retryable(row):
    return row.get("stop")=="error" and row.get("seconds",0)<1800 and row.get("charged_or_reserved_usd",0)<0.1


def failures():
    errors=[]
    live=is_active()
    for b in BENCHES:
        for arm in ARMS:
            rows=receipts(b,arm)
            if not live:
                for folder in (DATA/"results"/b/arm).glob("[0-9][0-9][0-9]"):
                    i=int(folder.name)
                    if i in rows:
                        continue
                    attempts=sorted(folder.glob("try-*"))
                    if attempts or (folder/"worker.log").exists():
                        last=attempts[-1] if attempts else folder
                        costs=[c.get("microdollars",c["reserved"]) for a in (attempts or [folder])
                               for c in read(a/"usage.json",[])]
                        rows[i]=dict(stop="error",reason="interrupted before final receipt; recover on resume",
                                     attempts=len(attempts) or 1,task=read(ROOT/"panels"/(b+".json"))[i]["id"],
                                     charged_or_reserved_usd=sum(costs)/1e6,log=str(last/"worker.log"))
            for i,row in rows.items():
                if row["stop"]=="error":
                    errors.append(dict(benchmark=b,arm=arm,index=i,task=row["task"],
                                       attempts=row.get("attempts",1),reason=row.get("reason","unknown"),
                                       retryable=retryable(row),log=row.get("log")))
    return errors


def is_active():
    import fcntl
    try:
        with (DATA/"batch.lock").open("rb") as f:
            fcntl.flock(f,fcntl.LOCK_SH|fcntl.LOCK_NB)
    except BlockingIOError:
        return True
    except FileNotFoundError:
        pass
    return False


def progress():
    live=is_active()
    state=read(DATA/"state.json",{})
    print("Runner:", "active" if live else "idle", "| last stage:",state.get("phase","not started"))
    if state.get("error"):
        print(state["error"])
    current=read(DATA/"current.json",{})
    if live and current.get("task") and state.get("phase")=="batch":
        print("Current:",current["benchmark"],current["arm"],current["task"],
              "| attempt",current["attempt"],"| elapsed seconds",max(0,int(time.time()-current["start"])))
    print("benchmark    method      recorded/total    passed    unproved    exceptions    remaining*")
    for b,tasks in panels().items():
        for arm in ARMS:
            rows=receipts(b,arm)
            passed=sum(r["passed"] for r in rows.values())
            errors=sum(r.get("stop")=="error" for r in rows.values())
            print(f"{b:12} {arm:10} {len(rows):4}/{len(tasks):<7} {passed:7} {len(rows)-passed-errors:11} {errors:13} {len(tasks)-len(rows):12}")
    print("* includes the current task until its first receipt is written.")


def compare():
    for b,tasks in panels().items():
        table={arm:receipts(b,arm) for arm in ARMS}
        paired=set.intersection(*[{i for i,r in rows.items() if r.get("stop")!="error"} for rows in table.values()])
        print(f"\n{b} | {len(paired)} common scored targets out of {len(tasks)}")
        print("method      passed/paired   requests    input_tokens    output_tokens    USD(receipts)   sum_seconds   missing_receipts")
        for arm,rows in table.items():
            sample=[rows[i] for i in paired]
            def total(key):
                return sum(r.get(key,0) for r in sample)
            print(f"{arm:10} {total('passed'):4}/{len(paired):<7} {total('requests'):8} {total('input'):15,} {total('output'):16,} {total('usd'):16.6f} {total('seconds'):13.1f} {total('missing_usage'):17}")
        for baseline in ARMS[1:]:
            wins=sum(table["ours"][i]["passed"] and not table[baseline][i]["passed"] for i in paired)
            losses=sum(table[baseline][i]["passed"] and not table["ours"][i]["passed"] for i in paired)
            print(f"ours vs {baseline}: ours only {wins}, baseline only {losses}")
        origins=[r["provenance"] for r in table["ours"].values() if r.get("passed") and "provenance" in r]
        retained=sum(r["retained_tokens"] for r in origins)
        final=sum(r["proof_tokens"] for r in origins)
        share=f"{100*retained/final:.2f}%" if final else "n/a"
        print(f"CelVerus skeleton across all scored successes: {retained}/{final} proof tokens ({share}), "
              f"{len(origins)}/{sum(r['passed'] for r in table['ours'].values())} proofs with provenance.")
        print("All recorded work, including exceptional and unpaired tasks:")
        for arm,rows in table.items():
            print(f"  {arm}: {sum(r['passed'] for r in rows.values())}/{len(tasks)} confirmed, "
                  f"{len(rows)} recorded, USD {sum(r['usd'] for r in rows.values()):.6f}")


def print_errors():
    errors=failures()
    print(f"Exceptions: {len(errors)}; within remaining budget: {sum(e['retryable'] for e in errors)}")
    for e in errors:
        print(e["benchmark"],e["arm"],e["index"],e["task"],e["reason"],
              "|", "retryable" if e["retryable"] else "budget exhausted", "|", e["log"])


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action",choices=("progress","compare","failures"))
    args=parser.parse_args()
    {"progress":progress,"compare":compare,"failures":print_errors}[args.action]()
