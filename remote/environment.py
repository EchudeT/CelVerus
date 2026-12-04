"""Select and initialize the Linux dependencies shared by all CodeVerify releases."""
import fcntl
import json
import os
from pathlib import Path
import subprocess
import sys


def locations(project):
    runs = project.parent.parent
    return runs, runs.parent / "shared"


def environment(project):
    runs, shared = locations(project)
    fixed = shared / "environment"
    if fixed.exists():
        return fixed.resolve()
    if fixed.is_symlink():
        raise RuntimeError("Shared environment target is missing: " + str(fixed.resolve()))
    legacy = list(runs.glob("*/runtime"))
    # Existing venv scripts and installed toolchains can embed their absolute paths.
    # Prefer a finished installation, then the most advanced partial installation.
    stages = ("setup.ready", "vostd/tools/verus/source/target-verus/release/verus",
              "bin/PromeX-Verus", "venv/bin/python", "cargo/bin/rustup", "assets/.ready")
    def rank(path):
        return tuple((path / item).is_file() for item in stages)
    candidates = [p for p in legacy if any(rank(p))]
    return max(candidates, key=lambda p: (rank(p), p.stat().st_mtime)) if candidates else fixed


def archive(project):
    runs, shared = locations(project)
    for path in (shared / "assets-v1.tar.gz", project.parent / "assets.tar.gz", *runs.glob("*/assets.tar.gz")):
        if path.is_file() and path.stat().st_size:
            return path
    return None


def prepare(project, data, fd):
    _, shared = locations(project)
    shared.mkdir(exist_ok=True)
    with (shared / "environment.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        base = environment(project)
        fixed = shared / "environment"
        if not fixed.exists():
            if base == fixed:
                base.mkdir()
            else:
                fixed.symlink_to(base, target_is_directory=True)
        print("Shared environment:", base, flush=True)
        for d in ("assets", "cache", "home", "tmp"):
            (base/d).mkdir(exist_ok=True)
        (data/"tmp").mkdir(exist_ok=True)
        env = dict(os.environ, CEL_RUNTIME=str(data), CEL_ENVIRONMENT=str(base), HOME=str(base/"home"),
                   TMPDIR=str(data/"tmp"), CARGO_HOME=str(base/"cargo"), RUSTUP_HOME=str(base/"rustup"),
                   NLTK_DATA=str(base/"assets/nltk_data"), XDG_CACHE_HOME=str(base/"cache"),
                   TIKTOKEN_CACHE_DIR=str(base/"cache/tiktoken"), PYTHONDONTWRITEBYTECODE="1",
                   ANONYMIZED_TELEMETRY="False", TOKENIZERS_PARALLELISM="false", RAYON_NUM_THREADS="2",
                   PATH=os.pathsep.join(map(str,[base/"venv/bin",base/"bin",base/"cargo/bin",os.environ["PATH"]])))
        clean = {k:v for k,v in env.items() if k not in ("CEL_API_BASE","CEL_API_KEY")}
        inherited = (fd,lock.fileno())
        if not (base/"assets/.ready").exists():
            bundle = archive(project)
            if bundle is None:
                raise FileNotFoundError("Missing shared assets archive in "+str(shared))
            subprocess.run(["tar","-xzf",bundle,"-C",base/"assets"],check=True,env=clean,pass_fds=inherited)
            (base/"assets/.ready").touch()
        if not (base/"setup.ready").exists():
            subprocess.run(["bash",project/"remote/setup.sh"],cwd=base,check=True,env=clean,pass_fds=inherited)
            (base/"setup.ready").touch()
        else:
            print("Reusing installed Python, Rust, Verus and baselines.",flush=True)
            # A setup.ready from an earlier release can predate these offline fixes.
            for name in ("task-local-verus-diagnostics", "bound-error-window"):
                patch = project/"04-baseline/kverus/patches"/(name+".patch")
                cmd = ["git","-C",base/"KVerus","apply"]
                if subprocess.run([*cmd,"--reverse","--check",patch],env=clean,
                                  stderr=subprocess.DEVNULL).returncode:
                    subprocess.run([*cmd,patch],check=True,env=clean)
        index = base / "assets/shared"
        documents = index / "comprehender/lemmas/documents.json"
        contents = json.dumps([str(index / "preprocessor/info.json")])
        if not documents.exists() or documents.read_text() != contents:
            pending = documents.with_suffix(".part")
            pending.write_text(contents)
            pending.replace(documents)
        return base, env


if __name__ == "__main__":
    project = Path(__file__).resolve().parents[1]
    sys.exit(0 if (environment(project)/"assets/.ready").exists() or archive(project) else 3)
