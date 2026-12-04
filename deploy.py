"""Run from the Windows account with SSH access to the CodeVerify server."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile
import tomllib

ROOT=Path(__file__).resolve().parent
WORKSPACE=ROOT.parent
RESEARCH=WORKSPACE/"research/formal-verification"
CACHE=WORKSPACE/".cache/celverus-deploy"
GITHUB="https://github.com/EchudeT/CelVerus.git"
HOST="jfeng@10.249.44.170"
REMOTE="/data1/jfeng/CodeVerify"
SSH=["ssh","-o","IdentitiesOnly=yes","-i",str(Path.home()/".ssh/id_rsa"),HOST]
SCP=["scp","-o","IdentitiesOnly=yes","-i",str(Path.home()/".ssh/id_rsa")]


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
    cfg=Path(os.environ.get("CODEX_HOME",Path.home()/".codex"))
    config=tomllib.loads((cfg/"config.toml").read_text(encoding="utf8"))
    provider=config["model_providers"][config["model_provider"]]
    key=os.environ.get(provider.get("env_key","")) or json.loads((cfg/"auth.json").read_text())["OPENAI_API_KEY"]
    base=provider["base_url"].rstrip("/")
    if not key or not base.startswith("https://"):
        raise RuntimeError("The current provider needs an HTTPS URL and an API key")
    return json.dumps(dict(base=base,key=key)).encode()


def remote(cmd,**kw):
    return subprocess.run([*SSH,cmd],**kw)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prepare",action="store_true",help="build local artifacts without SSH or model requests")
    args=parser.parse_args()
    CACHE.mkdir(parents=True,exist_ok=True)
    rev=git("rev-parse","HEAD",capture_output=True,text=True,check=True).stdout.strip()
    archive=assets()
    bundle=CACHE/f"{rev}.bundle"
    git("bundle","create",str(bundle),"main",check=True)
    print(f"Prepared {rev[:12]}, shared assets {archive.stat().st_size/2**20:.1f} MiB.",flush=True)
    if args.prepare:
        return
    credentials=api()
    dest=f"{REMOTE}/runs/{rev[:12]}"
    remote(f"set -eu; cd {REMOTE}; test -w .; umask 077; mkdir -p {dest}",check=True)
    # A normal non-forced push preserves any pre-existing remote history.
    pushed=git("push","-u","origin","main").returncode==0
    check=remote(f"test -d {dest}/project/.git",capture_output=True)
    if check.returncode:
        cloned=False
        if pushed:
            cloned=remote(f"cd {dest} && GIT_TERMINAL_PROMPT=0 git clone --branch main {GITHUB} project && git -C project checkout --detach {rev}").returncode==0
        if not cloned:
            subprocess.run([*SCP,str(bundle),f"{HOST}:{dest}/project.bundle"],check=True)
            remote(f"cd {dest} && git clone --branch main project.bundle project && git -C project checkout --detach {rev}",check=True)
    remote(f'test "$(git -C {dest}/project rev-parse HEAD)" = {rev}',check=True)
    if remote(f"test -s {dest}/assets.tar.gz",capture_output=True).returncode:
        subprocess.run([*SCP,str(archive),f"{HOST}:{dest}/assets.tar.gz.partial"],check=True)
        remote(f"mv {dest}/assets.tar.gz.partial {dest}/assets.tar.gz",check=True)
    remote(f"cd {dest}/project && python3 remote/start.py",input=credentials,check=True)
    print("Server log command:\ntail -f "+dest+"/runtime/batch.log")
    print("GitHub push:", "successful" if pushed else "pending; server received the local commit")


if __name__=="__main__":
    main()
