"""Resume pending and exceptional targets in the deployed release."""
import argparse
import shlex
from deploy import api, destination, git, remote, start


def repair_compiler(dest):
    """Apply the setup-only fix to the existing deployment, keeping its runtime."""
    patch=git("diff","--no-color","--no-ext-diff","9c0ddd755c44","--","remote/setup.sh",
              capture_output=True,check=True).stdout
    if not patch:
        raise SystemExit("The local compiler repair is missing.")
    installer="""import fcntl, pathlib, subprocess, sys
with pathlib.Path('../runtime/batch.lock').open('a') as lock:
    try:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        sys.exit('A batch is active. Wait for it to finish before repairing setup.')
    patch=sys.stdin.buffer.read()
    if subprocess.run(['git','apply','--reverse','--check','-'],input=patch,stderr=subprocess.DEVNULL).returncode:
        subprocess.run(['git','apply','--check','-'],input=patch,check=True)
        subprocess.run(['git','apply','-'],input=patch,check=True)
    print('Compiler repair installed in',pathlib.Path.cwd())
"""
    remote(f"cd {shlex.quote(dest+'/project')} && python3 -c {shlex.quote(installer)}",input=patch,check=True)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--failed-only",action="store_true",help="retry only exceptional/interrupted method-targets")
    parser.add_argument("--repair-compiler",action="store_true",help="repair the Python extension build in the deployed setup script before resuming")
    args=parser.parse_args()
    dest=destination()
    if args.repair_compiler:
        repair_compiler(dest)
    start(dest,"failed" if args.failed_only else "resume",api())
