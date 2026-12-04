"""Native crate layout, single-target proof editing and metered model transport."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from runpy import run_path

ROOT = Path(__file__).resolve().parents[1]
STUDY = ROOT/"03-studies/S012-shared-contract-cuts"
DATA = Path(os.environ.get("CEL_ENVIRONMENT", os.environ.get("CEL_RUNTIME", ROOT/"runtime"))).resolve()
sys.path[:0] = [str(STUDY/"03-experiments"), *[str(p) for p in (STUDY/"02-src").iterdir() if p.is_dir()]]
MODEL = "gpt-6.1-terra"
CAP = 100000
SEC = 1800


def write(path, data):
    tmp = path.with_suffix(".part")
    tmp.write_text(json.dumps(data, ensure_ascii=False, indent=2), encoding="utf8")
    tmp.replace(path)


def paths(bench):
    if bench == "mathspec":
        return DATA/"mathspec/benchmark", DATA/"verus-x86-linux"
    return DATA/"vostd/lock-protocol-rcu", DATA/"vostd/tools/verus/source/target-verus/release"


def verify_args(bench):
    args = ["--crate-type", "lib", "--edition=2021", "--num-threads", "2"]
    if bench == "cortenmm":
        lib = DATA/"extra"
        args += ["--crate-name","lock_protocol_rcu","--import",f"vstd_extra={lib}/vstd_extra.verusdata",
                 "--extern",f"vstd_extra={lib}/libvstd_extra.rlib"]
    return args


def verify(bench, crate, extra=(), *, timeout=240):
    _, verus = paths(bench)
    cmd = [str(verus/"verus"), *verify_args(bench), *extra, "src/lib.rs"]
    return subprocess.run(cmd,cwd=crate,capture_output=True,text=True,timeout=timeout)


def locate(raw, task, *, shifted=False):
    from path_induction import rep
    root = rep.syntax().parse(raw).root_node
    matches = [n for n in rep.walk(root) if n.type=="function_item"
               and n.child_by_field_name("name").text.decode()==task["name"]]
    same = [n for n in matches if n.start_point.row+1==task["line"]]
    matches = same or (matches if shifted else [])
    if len(matches)!=1 or not (body:=matches[0].child_by_field_name("body")):
        raise ValueError(f"unresolved target {task['id']}")
    return body


def changed_body(raw, task, reference=None):
    from contract_repair_dialogue import FORBIDDEN
    from path_induction import rep
    if reference is None:
        body = locate(raw, task, shifted=True)
    else:
        parser=rep.syntax()
        def named(data):
            return [fn for fn in rep.walk(parser.parse(data).root_node) if fn.type=="function_item"
                    and fn.child_by_field_name("name").text.decode()==task["name"]]
        originals=named(reference)
        revised=named(raw)
        pos=next((i for i,fn in enumerate(originals) if fn.start_point.row+1==task["line"]),None)
        if pos is None or len(originals)!=len(revised):
            return None
        def header(fn):
            body=fn.child_by_field_name("body")
            return rep.tokens(parser,fn.text[:body.start_byte-fn.start_byte]) if body else None
        if header(originals[pos])!=header(revised[pos]):
            return None
        body=revised[pos].child_by_field_name("body")
    if FORBIDDEN.search(body.text.decode()):
        return None
    # Reject nested trust escapes even if Rust tokenizes whitespace around macros.
    tokens = b" ".join(rep.tokens(rep.syntax(),body.text)).decode()
    if FORBIDDEN.search(tokens) or re.search(r"\b(?:include(?:_str|_bytes)?|macro_rules)\s*!",tokens):
        return None
    return body.text


class CapReached(BaseException):
    pass


class Meter:
    def __init__(self, folder):
        self.path = folder/"usage.json"
        self.calls = json.loads(self.path.read_text()) if self.path.exists() else []
        self.api = run_path(str(ROOT/"tools/model-api/run.py"))

    def call(self,model,messages,max_output_tokens,effort,timeout,**kw):
        if (model,effort)!=(MODEL,"low"):
            raise ValueError("unexpected model configuration")
        spent = float(os.environ.get("CEL_PRIOR_MICRODOLLARS",0)) + sum(c.get("microdollars",c["reserved"]) for c in self.calls)
        bound = sum(len(m["content"].encode())+64 for m in messages)+128
        if bound+5 >= CAP-spent:
            import tiktoken
            enc = tiktoken.get_encoding("o200k_base")
            bound = int(1.12*sum(len(enc.encode_ordinary(m["content"]))+64 for m in messages))+256
        output = min(max_output_tokens or 8000,8000,int((CAP-spent-bound)//5))
        if output < 1:
            raise CapReached("budget")
        row = dict(reserved=bound+output*5, output_cap=output)
        self.calls.append(row)
        write(self.path,self.calls)
        answer = self.api["call"](model,messages,output,effort,timeout,**kw)
        usage = answer.get("usage")
        if answer.get("returned_model")!=MODEL or not usage:
            raise RuntimeError("missing or unexpected model receipt")
        cached = (usage.get("input_tokens_details") or {}).get("cached_tokens",0)
        row.update(input=usage["input_tokens"],cached=cached,output=usage["output_tokens"],
                   microdollars=usage["input_tokens"]-.95*cached+5*usage["output_tokens"])
        write(self.path,self.calls)
        if spent+row["microdollars"]>CAP:
            raise CapReached("budget")
        return answer
