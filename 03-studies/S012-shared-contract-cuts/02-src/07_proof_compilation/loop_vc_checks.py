"""Check initiation and preservation separately in Verus's own labelled SMT queries."""
from pathlib import Path
import json
import re
import subprocess
import time

LABEL = re.compile(r"\(declare-const (%%location_label%%\d+) Bool\)")
KINDS = ("entry","step")


def kind(comment):
    if "invariant not satisfied before loop" in comment:
        return "entry"
    if "invariant not satisfied at end of loop" in comment or ("invariant" in comment and "continue" in comment):
        return "step"
    return ""


def independent_guards(assertion, labels):
    # Accept only leaf obligations of the positive native WP conjunction. Disabling
    # a sibling then removes that obligation while leaving all path hypotheses intact.
    stack=[]
    counts={}
    for token in re.findall(r'\(|\)|\|[^|]*\||"(?:[^"]|"")*"|[^\s()]+',assertion):
        if token=="(":
            stack.append(["",0,False])
            continue
        if token==")":
            if not stack:
                return False
            stack.pop()
        elif stack and stack[-1][1]==0:
            stack[-1][0]=token
        elif token in labels:
            if not stack or stack[-1][:2]!=["=>",1] or any(s[2] for s in stack):
                return False
            stack[-1][2]=True
            parents=stack[:-1]
            # The solver checks the negation of the verification condition.
            if len(parents)<2 or parents[0][0]!="assert" or parents[1][0]!="not":
                return False
            for head,index,_ in parents[2:]:
                if head not in ("and","or","=>","ite","let") or (head=="=>" and index!=2) or (head=="ite" and index<2) or (head=="let" and index!=2):
                    return False
            counts[token]=counts.get(token,0)+1
        if stack:
            stack[-1][1]+=1
    return not stack and set(counts)==set(labels)


def replay_script(log, target, first, last):
    lines=[]
    questions={}
    unsupported=set()
    eligible=False
    labels={}
    previous=""
    examined=False
    section=[]
    for line in log.splitlines():
        t=line.strip()
        if line.startswith(";; Function-"):
            eligible=line.startswith(";; Function-Def ") and line.split("::")[-1].strip()==target
            examined=False
            labels={}
            section=[]
        elif line.startswith(";; ") and "candidate.rs:" in line:
            m=re.search(r"candidate\.rs:(\d+):",line)
            eligible=eligible and bool(m and first<=int(m[1])<=last)
        if decl:=LABEL.fullmatch(t):
            labels[decl[1]]=kind(previous)
        if t=="(check-sat)":
            wanted={k for k in labels.values() if k}
            if eligible and wanted and not examined:
                index=next((i for i,x in enumerate(section) if x.strip()=="(assert" and
                            i+1<len(section) and section[i+1].strip().startswith("(not")),None)
                if index is None:
                    unsupported.update(wanted)
                else:
                    assertion="\n".join(x for x in section[index:] if not x.lstrip().startswith((";","(get-","(set-option")))
                    if not independent_guards(assertion,labels):
                        unsupported.update(wanted)
                    else:
                        group=len(questions)
                        questions[group]=sorted(wanted)
                        for mode in ("off",*sorted(wanted)):
                            lines.extend(["(push)",f'(echo "VC_{group}_{mode}")'])
                            for label,category in labels.items():
                                value=label if category==mode else "(not "+label+")"
                                lines.append("(assert "+value+")")
                            lines.extend(["(set-option :timeout 1800)","(check-sat)","(pop)"])
            examined=True
        elif not t.startswith(("(get-", "(eval ", "(exit)")):
            lines.append(line)
        if not examined:
            section.append(line)
        previous=t
    return "\n".join(lines),questions,unsupported


def local_checks(logs, exe, target, first, last, limit):
    results={k:[] for k in KINDS}
    deadline=time.monotonic()+limit
    for path in logs:
        if path.stat().st_size>32*1024**2:
            return dict.fromkeys(KINDS,"unknown")
        script,queries,unsupported=replay_script(path.read_text(encoding="utf8"),target,first,last)
        for k in unsupported:
            results[k].append("unknown")
        if not queries:
            continue
        if time.monotonic()>=deadline:
            return dict.fromkeys(KINDS,"timeout")
        try:
            p=subprocess.run([str(exe),"-in"],input=script,timeout=max(.1,deadline-time.monotonic()),
                             capture_output=True,text=True,encoding="utf8",errors="replace")
        except subprocess.TimeoutExpired:
            return dict.fromkeys(KINDS,"timeout")
        outputs=dict(re.findall(r"VC_(\d+_(?:off|entry|step))\s+(unsat|sat|unknown)\b",p.stdout))
        for j,kinds in queries.items():
            for k in kinds:
                valid=p.returncode==0 and "(error " not in p.stdout and outputs.get(f"{j}_off")=="unsat"
                results[k].append(outputs.get(f"{j}_{k}","unknown") if valid else "unknown")
    def summary(states):
        return "open" if "sat" in states else "proved" if states and set(states)=={"unsat"} else "unknown"
    return {k:summary(v) for k,v in results.items()}


def verify(panel, original, source, target, bounds, seconds, trace=False):
    """Return rustc's resolved spans and, on demand, Z3 checks for the native loop rules."""
    start=time.monotonic()
    empty=dict.fromkeys(KINDS,"unknown")
    with panel.sc.ext.scratch() as tmp:
        root=Path(tmp)
        tool=panel.sc.ext.native.SourceTools(original,root,1)
        tool.path.write_bytes(source.encode())
        cmd=[str(panel.RELEASE/"verus.exe"),"--output-json","--error-format=json","--multiple-errors","4",
             "--rlimit","30","--num-threads","1"]
        if trace:
            cmd+=["--log","smt","--log-dir",str(root/"logs")]
        proc=subprocess.Popen([*cmd,str(tool.path)],cwd=root,env=tool.env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,
                              text=True,encoding="utf8",errors="replace")
        try:
            out,err=proc.communicate(timeout=max(.1,seconds))
        except subprocess.TimeoutExpired:
            panel.sc.ext.native.stop_verifier(proc)
            proc.communicate()
            return dict(accepted=False,timeout=True,native=False,count=None,issues=[],local=empty)
        try:
            result=json.loads(out)["verification-results"]
        except (ValueError,KeyError):
            result={}
        native=bool(result.get("success") and proc.returncode==0)
        safe=False
        if native:
            try:
                safe=bool(tool.checker.proof_completion_code_change_is_safe(original,source))
            except panel.sc.ext.native.LYNETTE.LynetteCheckerError:
                pass
        issues=[]
        for line in err.splitlines():
            try:
                entry=json.loads(line)
            except ValueError:
                continue
            if entry.get("level")=="error" and entry.get("spans"):
                issues.append({k:entry[k] for k in ("message","spans")})
        left=seconds-(time.monotonic()-start)
        local=local_checks((root/"logs").glob("*.smt2"),panel.RELEASE/"z3.exe",target,*bounds,min(6,left)) if trace and left>.2 else empty
        for issue in issues if trace else ():
            k=kind(issue["message"])
            if k and any(z["is_primary"] and Path(z["file_name"]).name=="candidate.rs" and
                         bounds[0]<=z["line_start"]<=bounds[1] for z in issue["spans"]):
                local[k]="not_discharged"
        return dict(accepted=native and safe,native=native,timeout=False,count=result.get("errors"),issues=issues,local=local)
