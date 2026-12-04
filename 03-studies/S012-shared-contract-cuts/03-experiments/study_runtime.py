"""Shared repository paths, native MathSpec invocation and model-provider adapter."""
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import time

STUDY = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(STUDY.parent / 'S008-kverus-reproduction/03-experiments'))
import reproduce as rep


def txt(node):
    return node.text.decode()


def check(crate, extra):
    start = time.perf_counter()
    directory = os.environ.get('S012_VERUS_DIR')
    command = [str(rep.VERUS/'verus.exe')]
    env = None
    if directory:
        bundle = Path(directory)
        version = json.loads((bundle/'version.json').read_text())['verus']
        sysroot = rep.VENDOR/'rustup/toolchains'/version['toolchain']
        command = [str(bundle/'rust_verify.exe'), '--sysroot', str(sysroot)]
        env = dict(os.environ, VERUS_ROOT=str(bundle), VERUS_Z3_PATH=str(bundle/'z3.exe'),
                   PATH=str(sysroot/'bin')+os.pathsep+os.environ['PATH'])
    result = subprocess.run([*command,'--crate-type','lib','--num-threads','2',
                             '--error-format=json',*extra,'src/lib.rs'], cwd=crate,
                            env=env,capture_output=True,timeout=240)
    return result,round(time.perf_counter()-start,3)


def model_api():
    spec = importlib.util.spec_from_file_location('model_api', rep.ROOT/'tools/model-api/run.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module
