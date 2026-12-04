"""Locate open postconditions on each side of an admissible induction step."""
from dataclasses import dataclass
import re

from induction_frames import ind, j, p
from contract_repair_dialogue import Task


@dataclass(frozen=True)
class Branches:
    guard: str
    calls: str

    @classmethod
    def from_transition(cls, code):
        node = j.fs.node(code)
        if node is None or node.type != "if_expression" or p.arg(node,"alternative") is not None:
            return None
        return cls(j.fs.text(p.arg(node,"condition")),p.arg(node,"consequence").text.decode()[1:-1].strip())

    def render(self, fills, goals=()):
        source = ["{","if "+self.guard+" {",self.calls]
        offsets = {}
        for branch in ("step","base"):
            if branch=="base":
                source.append("} else {")
            if fills.get(branch):
                source.append(fills[branch])
            for i,goal in enumerate(goals):
                offset=sum(line.count("\n")+1 for line in source)
                source.append("assert("+goal+");")
                offsets[offset]=(branch,i)
        source.extend(["}","}"])
        return "\n".join(source),offsets


def open_goals(native, offsets, file, first_line):
    result={"step":[],"base":[]}
    for error in native["errors"]:
        if error["message"]=="postcondition not satisfied":
            continue
        if error["message"]!="assertion failed":
            return {}
        for path,line,_ in error["spans"]:
            key=offsets.get(line-first_line) if path.replace("\\","/")==file else None
            if key is None:
                return {}
            side,idx=key
            if idx not in result[side]:
                result[side].append(idx)
    return result


def base_candidates(decl, frame, catalog):
    """Specialize the complement of a positive sequence-length guard to the empty sequence."""
    guard=p.unwrap(j.fs.node(frame.guard))
    pair=p.binary(guard,">")
    if not pair or j.fs.text(pair[1])!="0":
        return []
    length=ind.spec_application(pair[0])
    if not length or length[0]!="len" or len(length[1])!=1 or not length[2]:
        return []
    seq=j.fs.text(length[1][0])
    ty=decl.params.get(seq,"")
    if not ty.startswith("Seq<") or not ty.endswith(">"):
        return []
    fact=f"assert({seq} == Seq::<{ty[4:-1]}>::empty());"
    reveals=[]
    for goal in j.clauses(decl,"ensures"):
        for node in j.subterms(goal):
            app=ind.spec_application(node)
            if not app:
                continue
            name=app[0]
            if name.startswith("Self::") and re.fullmatch(r"\w+",decl.owner or ""):
                name=decl.owner+"::"+name[6:]
            elif "::" in name or app[2]:
                continue
            short=name.split("::")[-1]
            defs=[d for d in catalog.byname.get(short,()) if d.mode=="spec" and
                  d.module==decl.module and d.owner==decl.owner and len(d.params)==len(app[1])]
            reveal="reveal("+name+");"
            if len(defs)==1 and reveal not in reveals:
                reveals.append(reveal)
    # Prefer a short base proof. Append combinations only when a single fact is insufficient.
    reveals=reveals[:2]
    return list(dict.fromkeys([fact,*reveals,*[fact+"\n"+r for r in reveals],
                               "\n".join([fact,*reveals])]))


def residual_prompt(dialogue, frame, branch, goals, previous, feedback, reads):
    scope=frame.guard if branch=="step" else "!("+frame.guard+")"
    calls=frame.calls if branch=="step" else "(none in this branch)"
    goal="\n".join(goals)
    evidence=dialogue.index.lookup(goal+" "+calls,2900,4)
    return "\n\n".join(x for x in [
        "Complete one branch in Verus. Return only statements to insert after the established calls, "
        "in a body fence. You may request an interface in a read fence. The surrounding induction is fixed.",
        dialogue.owner,dialogue.head,"Active branch: "+scope,"Established calls:\n"+calls,
        "Open goals:\n"+goal,"Visible definitions and contracts:\n"+evidence,reads,
        ("Last fragment:\n"+previous) if previous else "",feedback] if x)


def fragments(dialogue, answer, previous):
    queries,choices=Task.parse(dialogue,answer,previous,"")
    return queries,[body for body,measure in choices if not measure and
                    not re.search(r"\b(?:return|break|continue|fn)\b",body)]
