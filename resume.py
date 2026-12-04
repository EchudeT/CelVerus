"""Resume pending and exceptional targets in the deployed release."""
import argparse
import re
import shlex
from deploy import REMOTE, api, destination, git, remote, start


def repair_compiler(dest):
    """Apply the setup-only fix to the existing deployment, keeping its runtime."""
    patch=git("diff","--no-color","--no-ext-diff","9c0ddd755c44","ffec963bb386","--","remote/setup.sh",
              capture_output=True,check=True).stdout
    if not patch:
        raise SystemExit("The local compiler repair is missing.")
    install(dest,patch)


def repair_environment(dest):
    rev=git("log","-1","--format=%H","--diff-filter=A","--","remote/environment.py",
            check=True,capture_output=True,text=True).stdout.strip()
    files=["remote/"+name for name in ("environment.py","start.py","setup.sh","common.py","batch.py")]
    patch=git("diff","--no-color","--no-ext-diff",rev+"^",rev,"--",*files,check=True,capture_output=True).stdout
    install(dest,patch)


def install(dest,patch):
    installer="""import fcntl, pathlib, subprocess, sys
pathlib.Path('../runtime').mkdir(exist_ok=True)
with pathlib.Path('../runtime/batch.lock').open('a') as lock:
    try:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        sys.exit('A batch is active. Wait for it to finish before repairing setup.')
    patch=sys.stdin.buffer.read()
    if subprocess.run(['git','apply','--reverse','--check','-'],input=patch,stderr=subprocess.DEVNULL).returncode:
        subprocess.run(['git','apply','--check','-'],input=patch,check=True)
        subprocess.run(['git','apply','-'],input=patch,check=True)
    print('Setup repair installed in',pathlib.Path.cwd())
"""
    remote(f"cd {shlex.quote(dest+'/project')} && python3 -c {shlex.quote(installer)}",input=patch,check=True)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--failed-only",action="store_true",help="retry only exceptional/interrupted method-targets")
    parser.add_argument("--run",help="existing deployed run directory (12 hexadecimal characters)")
    parser.add_argument("--repair-environment",action="store_true",help="upgrade the existing launcher to share installations before resuming")
    parser.add_argument("--repair-compiler",action="store_true",help="repair the Python extension build in the deployed setup script before resuming")
    args=parser.parse_args()
    if args.run and not re.fullmatch(r"[0-9a-f]{12}",args.run):
        parser.error("--run must identify a 12-character deployment directory")
    dest=f"{REMOTE}/runs/{args.run}" if args.run else destination()
    if args.repair_compiler:
        repair_compiler(dest)
    if args.repair_environment:
        repair_environment(dest)
    start(dest,"failed" if args.failed_only else "resume",api())
