"""Join model edits at lexical proof holes, with argument grounding from the masked caller."""
from dataclasses import dataclass
from itertools import islice, product
import re

import residual_proof as proof


HOLE = "/*?*/"
j = proof.j


@dataclass(frozen=True)
class Sketch:
    body: str
    sources: tuple


@dataclass(frozen=True)
class Candidate:
    body: str
    erased: str
    measure: str
    sources: tuple
    fills: tuple


def unique(items):
    return list(dict.fromkeys(items))


def combine(a, b):
    return tuple(unique((*a, *b)))


def decode(text):
    parts = proof.local.sections(text)
    result = proof.decode(text)
    for key in ("plan", "step"):
        if parts.get(key) and (body := proof.local.clean_stmts(parts[key])):
            result[key] = body
    return result


def replace_at(body, position, statement):
    parts = body.split(HOLE)
    return HOLE.join(parts[:position+1]) + statement + HOLE.join(parts[position+1:])


class Book:
    def __init__(self):
        self.plans = []
        self.step = []
        self.measures = []
        self.names = []
        self.relations = []

    def add(self, data, key):
        if data.get("measure"):
            self.measures.insert(0, (data["measure"], key))
        if data.get("read"):
            self.names.append((data["read"], key))
        plans, steps = [], []
        for field in ("plan", "rust", "step"):
            if body := data.get(field):
                body = "\n".join(v for v in (data.get("helper"), body) if v)
                plans.append(Sketch(body, (key,)))
                if HOLE not in body:
                    steps.append(Sketch(body, (key,)))
        if condition := data.get("case"):
            self.relations.append(condition)
            a, b = data.get("then", HOLE), data.get("else", HOLE)
            plans.append(Sketch("if { "+condition+" } {\n"+a+"\n} else {\n"+b+"\n}", (key,)))
        if cut := data.get("cut"):
            self.relations.append(cut)
            plans.append(Sketch(proof.claim(cut, data.get("derive", HOLE))+"\n"+data.get("use", HOLE), (key,)))
        joined = []
        for plan, inserts in [*((p, steps) for p in self.plans[:6]), *((p, self.step[:5]) for p in plans)]:
            for index in range(min(2, plan.body.count(HOLE))):
                for step in inserts:
                    if step.sources != plan.sources:
                        joined.append(Sketch(replace_at(plan.body,index,step.body),combine(plan.sources,step.sources)))
        self.plans = unique([*plans, *joined, *self.plans])[:20]
        self.step = unique([*steps, *self.step])[:8]

    def cards(self, raw, target, evidence, read="", previous="", observation=""):
        header = raw[target.node.start_byte:j.p.arg(target.node,"body").start_byte].decode().strip()
        header = header if len(header)<=3900 else header[:2400]+" [...] "+header[-1400:]
        focus = header + " " + " ".join(self.relations[-2:])
        index = evidence.index
        requested = proof.local.words(read)
        roots = proof.local.words(focus)
        if "@" in focus:
            roots.add("view")
        if "[" in focus:
            roots.add("index")
        direct = [e for e in index.pool if e.name in roots]
        children = set().union(*(proof.local.words(e.text) for e in direct)) if direct else set()
        named = [e for e in index.pool if e.name in requested]
        nearby = sorted((e for e in index.pool if e.name in children),key=lambda e:e.rank)
        support = sorted((e for e in index.pool if "proof fn " in e.text and e.name not in roots),
                         key=lambda e:(-len((roots|children)&proof.local.words(e.text)),e.rank))
        # Reserve places for both the operator definition and a lemma that can change the state.
        order = unique([*named, *sorted(direct,key=lambda e:e.rank)[:3], *support[:2],
                        *sorted(direct,key=lambda e:e.rank)[3:], *nearby, *index.select(focus,6,3500)])
        shown, total = [], 0
        for entry in order:
            line = entry.text
            if len(line)>1700:
                line=line[:1200]+" [...] "+line[-350:]
            if total+len(line)<=5100:
                shown.append(line)
                total+=len(line)
            if len(shown)>=12:
                break
        return "\n".join(x for x in (
            "Supply the mathematical step for this one Verus function. In a plan fence give a short ghost "
            "proof sketch. You may leave /*?*/ at up to two statement positions: the compiler instantiates "
            "visible lemmas and unfolds specs there. A step fence fills one hole in an earlier sketch. "
            "A measure fence supplies decreases. You may instead send a cut or case Boolean with optional "
            "derive/use or then/else fences. A read fence names needed declarations. Keep the original contract.",
            evidence.owner, header, *shown, "Available proof names "+", ".join(evidence.names[:18]) if evidence.names else "",
            "Previous sketch:\n"+previous[:1700] if previous else "",
            "Verifier at the open step:\n"+observation[:800] if observation else "") if x)


def named_calls(evidence, state, names):
    words = proof.local.words(names)
    env = {**evidence.target.params, **dict(state.bind)}
    for entry in evidence.index.pool:
        if entry.name not in words:
            continue
        if "spec fn " in entry.text and "opaque" in entry.text:
            yield "reveal("+entry.path+");"
        if "proof fn " not in entry.text:
            continue
        for decl in evidence.cat.byname.get(entry.name, ()):
            if decl.mode != "proof" or decl is evidence.target:
                continue
            choices=[]
            for name, typ in decl.params.items():
                vals=[var for var,t in env.items() if t==typ]
                vals.sort(key=lambda var:(var!=name,var))
                choices.append(vals[:3])
            for args in islice(product(*choices), 6):
                yield j.ct.induction.branch.call_text(decl.name if "self" in decl.params else entry.path,
                                                      decl.params, dict(zip(decl.params,args)))


def candidates(book, evidence, state, program=False):
    plans = unique([*book.plans[:8],Sketch(HOLE,())]) if book.names or program else book.plans[:8] or [Sketch(HOLE, ())]
    metrics = list(dict.fromkeys(book.measures))[:3]+[("", "")]
    names = list(reversed(book.names[-3:]))
    if program:
        names = [(" ".join(evidence.names),"")]
    # The model can name a declaration in either its plan or a read operation.
    selected = [(stmt,key) for namestr,key in names for stmt in named_calls(evidence,state,namestr)]
    if book.plans:
        selected += [(stmt,book.plans[0].sources[-1]) for stmt in named_calls(evidence,state,book.plans[0].body)]
    generic = [body for kind,body in evidence.tactics(state) if body and kind not in ("nonlinear_arith","bit_vector")]
    for goal in book.relations[-3:]:
        generic.extend(evidence.touches(state.with_goal(goal)))
    options = unique([*selected,*((b,"") for b in generic)])[:10]
    # First test each actual sketch with no synthesized instructions, then search all tuples in each retained pocket.
    for injection in (False,True):
        for plan in plans:
            template=plan.body
            count=template.count(HOLE)
            if count>2:
                continue
            sites=[template] if count else [HOLE+"\n"+template,template+"\n"+HOLE]
            for site in sites if injection else [template]:
                empty=site.replace(HOLE,"")
                choices=[("", ""),*options[:4 if site.count(HOLE)==2 else 10]]
                fillings=product(choices,repeat=site.count(HOLE)) if injection else [()]
                for cells in fillings:
                    if injection and not any(b for b,_ in cells):
                        continue
                    code=site
                    for body,_ in cells:
                        code=code.replace(HOLE,body,1)
                    code=code.replace(HOLE,"")
                    ids=tuple(unique([*plan.sources,*(k for _,k in cells if k)]))
                    for metric,origin in metrics:
                        yield Candidate(code,empty,metric,combine(ids,(origin,) if origin else ()),
                                        tuple(b for b,_ in cells if b))
