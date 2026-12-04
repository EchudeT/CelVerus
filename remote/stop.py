"""Stop this release's detached runner and workers, preserving its receipts."""
import fcntl
import os
from pathlib import Path
import signal
import sys
import time


def stop(project):
    project=project.resolve()
    runtime=project.parent/"runtime"
    if not (runtime/"batch.lock").is_file():
        return
    with (runtime/"batch.lock").open("rb") as lock:
        try:
            fcntl.flock(lock,fcntl.LOCK_SH|fcntl.LOCK_NB)
            print("Previous batch idle.")
            return
        except BlockingIOError:
            pass
        pid=int((runtime/"pid").read_text())
        proc=Path("/proc")/str(pid)
        cmd=(proc/"cmdline").read_bytes().split(b"\0")
        if os.fsencode(project/"remote/start.py") not in cmd or b"--worker" not in cmd:
            raise RuntimeError("Active lock owner could not be identified in "+str(runtime))
        frozen=[]
        def freeze(parent):
            try:
                os.kill(parent,signal.SIGSTOP)
                frozen.append(parent)
                taskdir=Path("/proc")/str(parent)/"task"
                children=set()
                for thread in taskdir.iterdir():
                    children.update(map(int,(thread/"children").read_text().split()))
                for child in children:
                    freeze(child)
            except (ProcessLookupError,FileNotFoundError):
                pass
        try:
            freeze(pid)
            for child in reversed(frozen):
                try:
                    os.kill(child,signal.SIGTERM)
                except ProcessLookupError:
                    pass
        finally:
            for child in reversed(frozen):
                try:
                    os.kill(child,signal.SIGCONT)
                except ProcessLookupError:
                    pass
        for _ in range(100):
            try:
                fcntl.flock(lock,fcntl.LOCK_SH|fcntl.LOCK_NB)
                print("Previous runner stopped. Receipts kept in",runtime)
                return
            except BlockingIOError:
                time.sleep(.1)
        raise RuntimeError("Previous batch still holds its lock in "+str(runtime))


if __name__=="__main__":
    stop(Path(sys.argv[1]))
