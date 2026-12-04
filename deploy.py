"""Run from the Windows account with SSH access to the CodeVerify server."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
import tomllib
import uuid

ROOT=Path(__file__).resolve().parent
WORKSPACE=ROOT.parent
RESEARCH=WORKSPACE/"research/formal-verification"
CACHE=WORKSPACE/".cache/celverus-deploy"
GITHUB="https://github.com/EchudeT/CelVerus.git"
HOST="jfeng@10.249.44.170"
REMOTE="/data1/jfeng/CodeVerify"
def client(name):
    if os.name=="nt":
        native=Path(os.environ["SystemRoot"])/"System32/OpenSSH"/(name+".exe")
        if native.is_file():
            return str(native)
    return shutil.which(name) or name


OPTIONS=["-o","ConnectTimeout=12","-o","ServerAliveInterval=15","-o","ServerAliveCountMax=3",
         "-o","IdentitiesOnly=yes","-i",str(Path.home()/".ssh/id_rsa")]
SSH=[client("ssh"),*OPTIONS,HOST]
SCP=[client("scp"),*OPTIONS]


def transport(args,*,check=False,capture_output=False,**kw):
    # Each retried remote operation is a probe, guarded install or locked start.
    transient=("kex_exchange_identification","connection closed","connection reset",
               "connection timed out","broken pipe","timeout, server","connection refused")
    for attempt,delay in enumerate((3,8,20,0),1):
        p=subprocess.run(args,stdout=subprocess.PIPE if capture_output else None,stderr=subprocess.PIPE,**kw)
        detail=p.stderr.decode(errors="replace").strip()
        if p.returncode==0:
            return p
        if not any(s in detail.lower() for s in transient):
            break
        if not delay:
            break
        print(f"SSH connection interrupted ({attempt}/4). Retrying in {delay}s. {detail}",file=sys.stderr,flush=True)
        time.sleep(delay)
    if check or p.returncode==255 or (args[0]==SCP[0] and p.returncode):
        raise SystemExit(f"SSH transfer/command stopped (exit {p.returncode}). {detail}")
    return p


def destination():
    marker=CACHE/"active-run.txt"
    if marker.exists():
        revision=marker.read_text().strip()
        if len(revision)==12 and all(c in "0123456789abcdef" for c in revision):
            return f"{REMOTE}/runs/{revision}"
    rev=git("rev-parse","--short=12","HEAD",capture_output=True,text=True,check=True).stdout.strip()
    return f"{REMOTE}/runs/{rev}"


def git(*args,**kw):
    return subprocess.run(["git","-c",f"safe.directory={ROOT.as_posix()}",*args],cwd=ROOT,**kw)


def assets():
    archive=CACHE/"assets-v1.tar.gz"
    if archive.exists():
        return archive
    vendor=RESEARCH/"90-resources/vendor"
    model=vendor/"models/nomic-embed-text-v1.5"
    shared=RESEARCH/"03-studies/S008-kverus-reproduction/04-results/20261116-001/shared"
    with tempfile.NamedTemporaryFile(dir=CACHE,delete=False) as f:
        tmp=Path(f.name)
    try:
        with tarfile.open(tmp,"w:gz",compresslevel=1) as out:
            out.add(model/"onnx/model.onnx",arcname="nomic/onnx/model.onnx")
            out.add(model/"tokenizer.json",arcname="nomic/tokenizer.json")
            out.add(shared/"comprehender",arcname="shared/comprehender")
            out.add(shared/"preprocessor/info.json",arcname="shared/preprocessor/info.json")
            out.add(vendor/"python/nltk_data",arcname="nltk_data")
        os.replace(tmp,archive)
    finally:
        tmp.unlink(missing_ok=True)
    return archive


def api():
    local=WORKSPACE/".research-local/provider.json"
    if local.is_file():
        data=json.loads(local.read_text(encoding="utf8"))
        if not data["base"].startswith("https://") or not data["key"]:
            raise RuntimeError("Invalid local research provider configuration")
        return json.dumps(dict(base=data["base"].rstrip("/"),key=data["key"])).encode()
    cfg=Path(os.environ.get("CODEX_HOME",Path.home()/".codex"))
    config=tomllib.loads((cfg/"config.toml").read_text(encoding="utf8"))
    provider=config["model_providers"][config["model_provider"]]
    key=os.environ.get(provider.get("env_key","")) or json.loads((cfg/"auth.json").read_text())["OPENAI_API_KEY"]
    base=provider["base_url"].rstrip("/")
    if not key or not base.startswith("https://"):
        raise RuntimeError("The current provider needs an HTTPS URL and an API key")
    return json.dumps(dict(base=base,key=key)).encode()


def remote(cmd,**kw):
    return transport([*SSH,cmd],**kw)


def start(dest, mode, credentials):
    request=uuid.uuid4().hex
    remote(f"python3 {dest}/project/remote/start.py {mode} {request}",input=credentials,check=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument("--prepare",action="store_true",help="build local artifacts without SSH or model requests")
    mode.add_argument("--check-ssh",action="store_true",help="only test the deployment client's SSH login and directory access")
    mode.add_argument("--stop",action="store_true",help="stop the last deployed queue and preserve its receipts")
    mode.add_argument("--push-only",action="store_true",help="publish main to GitHub and save that revision for SSH deployment")
    mode.add_argument("--ssh-only",action="store_true",help="deploy the saved GitHub revision over SSH")
    args=parser.parse_args()
    if args.stop:
        remote(f"python3 - {destination()}/project",input=(ROOT/"remote/stop.py").read_bytes(),check=True)
        return
    if args.check_ssh:
        print(f"SSH client: {SSH[0]}",flush=True)
        remote(f"cd {REMOTE} && test -w . && pwd",check=True)
        return
    CACHE.mkdir(parents=True,exist_ok=True)
    published=CACHE/"github-main.txt"
    if args.ssh_only:
        if not published.exists():
            raise SystemExit("Run --push-only with the VPN connected first.")
        rev=published.read_text().strip()
        if len(rev)!=40 or any(c not in "0123456789abcdef" for c in rev):
            raise SystemExit("Invalid release record. Run --push-only again.")
        current=git("rev-parse","refs/heads/main",capture_output=True,text=True,check=True).stdout.strip()
        if current!=rev:
            raise SystemExit("The last published revision differs from local main. Run --push-only before --ssh-only.")
    else:
        rev=git("rev-parse","refs/heads/main",capture_output=True,text=True,check=True).stdout.strip()
    bundle=CACHE/f"{rev}.bundle"
    if not bundle.exists():
        if args.ssh_only:
            raise SystemExit("Local release bundle missing. Run --push-only again.")
        git("bundle","create",str(bundle),"main",check=True)
    pushed=args.ssh_only
    if not args.ssh_only and not args.prepare:
        pushed=git("push","origin",f"{rev}:refs/heads/main").returncode==0
        if pushed:
            with tempfile.NamedTemporaryFile(dir=CACHE,mode="w",delete=False) as receipt:
                receipt.write(rev)
            os.replace(receipt.name,published)
            print(f"Published {rev[:12]} to GitHub.",flush=True)
        if args.push_only:
            if not pushed:
                raise SystemExit("GitHub push failed. Check Git credentials and retry --push-only.")
            return
    if args.prepare:
        archive=assets()
        print(f"Prepared {rev[:12]}, shared assets {archive.stat().st_size/2**20:.1f} MiB.",flush=True)
        return
    credentials=api()
    dest=f"{REMOTE}/runs/{rev[:12]}"
    print(f"SSH client: {SSH[0]}   Target: {HOST}",flush=True)
    remote(f"set -eu; cd {REMOTE}; test -w .; umask 077; mkdir -p {dest}",check=True)
    check=remote(f"test -d {dest}/project/.git",capture_output=True)
    if check.returncode:
        cloned=False
        if pushed:
            cloned=remote(f"cd {dest} && (test -d project/.git || GIT_TERMINAL_PROMPT=0 git clone --branch main {GITHUB} project) && git -C project checkout --detach {rev}").returncode==0
        if not cloned:
            transport([*SCP,str(bundle),f"{HOST}:{dest}/project.bundle"],check=True)
            remote(f"cd {dest} && (test -d project/.git || git clone --branch main project.bundle project) && git -C project fetch ./../project.bundle main && git -C project checkout --detach {rev}",check=True)
    remote(f'test "$(git -C {dest}/project rev-parse HEAD)" = {rev}',check=True)
    probe=remote(f"python3 {dest}/project/remote/environment.py",capture_output=True)
    if probe.returncode not in (0,3):
        raise SystemExit("Shared environment lookup failed: "+probe.stderr.decode(errors="replace"))
    if probe.returncode==3:
        archive=assets()
        shared=f"{REMOTE}/shared"
        remote(f"umask 077; mkdir -p {shared}",check=True)
        temp=f"{shared}/assets-{uuid.uuid4().hex}.partial"
        transport([*SCP,str(archive),f"{HOST}:{temp}"],check=True)
        remote(f"mv {temp} {shared}/assets-v1.tar.gz",check=True)
    if (CACHE/"active-run.txt").is_file() and destination()!=dest:
        remote(f"python3 - {destination()}/project",input=(ROOT/"remote/stop.py").read_bytes(),check=True)
    (CACHE/"active-run.txt").write_text(rev[:12])
    start(dest,"pending",credentials)
    print("Server log command:\ntail -f "+dest+"/runtime/batch.log")
    print("GitHub push:", "successful" if pushed else "pending; server received the local commit")


if __name__=="__main__":
    main()
