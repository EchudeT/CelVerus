"""Join a finite projection of caller assumptions to constant-specialized proof obligations."""
from dataclasses import dataclass
import json
import re

import premise_join as joined

j=joined.j
SCALARS={"nat","int","usize","isize",*(k+str(n) for k in ("u","i") for n in (8,16,32,64,128))}
CAP=128


def type_name(value):
    return value.lstrip("&").strip().split("<")[0].split("::")[-1]


def fields(catalog):
    found={}
    for raw in catalog.modules.values():
        for n in j.p.rep.walk(j.p.rep.syntax().parse(raw).root_node):
            if n.type!="struct_item":
                continue
            body=j.p.arg(n,"body")
            if body is None:
                continue
            owner=j.fs.text(j.p.arg(n,"name"))
            for f in body.named_children:
                name,ty=j.p.arg(f,"name"),j.p.arg(f,"type")
                if name is not None and ty is not None:
                    found.setdefault((owner,j.fs.text(name)),set()).add(j.fs.text(ty))
    return found


def scalar_type(n,target,types):
    n=j.p.unwrap(n)
    if n.type in ("identifier","self"):
        result=target.params.get(j.fs.text(n),"")
        return target.owner if result=="Self" else result
    if n.type=="field_expression":
        owner=scalar_type(j.p.arg(n,"value"),target,types)
        matches=types.get((type_name(owner),j.fs.text(j.p.arg(n,"field"))),())
        return next(iter(matches)) if len(matches)==1 else ""
    return ""


def occurrences(n):
    if n.type in j.sr.BINDERS:
        return
    if n.type in ("identifier","self","field_expression"):
        yield n
    for c in n.named_children:
        yield from occurrences(c)


def substitute(raw,axis,value):
    n=j.parse_formula(raw)
    if n is None:
        return raw
    edits=[]
    end=-1
    for v in occurrences(n):
        if v.start_byte>=end and j.form(v)==axis:
            edits.append((v.start_byte-n.start_byte,v.end_byte-n.start_byte))
            end=v.end_byte
    result=n.text
    for a,b in reversed(edits):
        result=result[:a]+value.encode()+result[b:]
    return result.decode()


@dataclass(frozen=True)
class Axis:
    term: str
    ty: str
    unary: tuple
    context: tuple
    goal: str
    bindings: tuple
    origin: str

    @property
    def key(self):
        return j.normalized(self.term)

    def bind(self,body):
        return "\n".join([*("let "+name+": "+ty+" = "+source+";" for source,name,ty in self.bindings),body])


def axes(catalog,target):
    types=fields(catalog)
    pre=[j.fs.text(n) for n in joined.atoms(j.clauses(target,"requires"))]
    env=set(target.params)
    prefix="guard_scalar_"
    while prefix.encode() in catalog.modules[target.file]:
        prefix+="_"
    bindings={}
    for n in [*j.clauses(target,"requires"),*j.clauses(target,"ensures")]:
        for term in occurrences(n):
            ty=scalar_type(term,target,types)
            if term.type=="field_expression" and ty in SCALARS:
                bindings.setdefault(j.fs.text(term),(prefix+str(len(bindings)),ty))
    def lower(raw):
        for src,(name,_) in bindings.items():
            raw=substitute(raw,j.normalized(src),name)
        return raw
    choices={}
    for post in j.clauses(target,"ensures"):
        goal=j.fs.text(post)
        for node in occurrences(post):
            ty=scalar_type(node,target,types)
            if ty not in SCALARS:
                continue
            term,key=j.fs.text(node),j.form(node)
            bounds=[]
            for given in pre:
                remaining=substitute(given,key,"__projection")
                if "__projection" in remaining and not (j.sr.words(remaining) & env):
                    bounds.append(given)
            if not bounds:
                continue
            data=Axis(lower(term),ty,tuple(map(lower,bounds)),tuple(map(lower,pre)),lower(goal),
                      tuple((src,*v) for src,v in bindings.items()),term)
            choices[data]=(-len(bounds),len(term))
    return sorted(choices,key=choices.get)[:3]


def limits(ty):
    if ty in ("int","nat"):
        return (None if ty=="int" else 0),None
    width=64 if ty.endswith("size") else int(ty[1:])
    return (0,2**width-1) if ty.startswith("u") else (-(2**(width-1)),2**(width-1)-1)


def allowed(axis,n):
    lo,hi=limits(axis.ty)
    return (lo is None or lo<=n) and (hi is None or n<=hi)


def defaults(axis):
    digits={int(s.replace("_","")) for v in axis.unary for s in re.findall(r"(?<![\w])\d[\d_]*",v)}
    vals=sorted(n for n in ({-1,0,1}|{v+d for v in digits for d in (-1,0,1)}) if allowed(axis,n))
    if vals and vals[-1]-vals[0]<CAP:
        return list(range(vals[0],vals[-1]+1))
    return vals[:CAP]


def question(axis):
    facts=[substitute(f,axis.key,"v") for f in axis.unary]
    return "\n".join(["Describe all scalar values v allowed by these Verus predicates using at most 128 distinct integers.",
            "Give a finite superset; fewer extra values are better. Output JSON with 'series', an array of records "
            "{first, multiplier, increment, count}. Each emits count integers starting at first with next = multiplier * current + increment. "
            "All four fields are decimal integers. Use an empty array if no small cover exists.",
            "Type: "+axis.ty+(" (32 or 64 bits)" if axis.ty.endswith("size") else ""),
            *("Predicate: "+f for f in facts)])


def decode(axis,answer):
    txt=re.sub(r"^(?:```(?:json)?\s*)|(?:\s*```)$","",answer.strip(),flags=re.I)
    try:
        data=json.loads(txt)
    except ValueError:
        return []
    series=data.get("series") if isinstance(data,dict) else None
    if not isinstance(series,list) or len(series)>CAP:
        return []
    vals=set()
    for row in series:
        keys=("first","multiplier","increment","count")
        if not isinstance(row,dict) or any(type(row.get(k)) is not int for k in keys):
            return []
        n,m,b,count=(row[k] for k in keys)
        if not 1<=count<=CAP or max(x.bit_length() for x in (n,m,b))>256:
            return []
        for _ in range(count):
            if n.bit_length()>256:
                return []
            if allowed(axis,n):
                vals.add(n)
            if len(vals)>CAP:
                return []
            n=m*n+b
    return sorted(vals)


def literal(n,ty):
    if ty in ("int","nat"):
        return "("+str(n)+ty+")"
    if ty in ("usize","isize") and (n>=2**(31 if ty=="isize" else 32) or n<-(2**31)):
        return "("+str(n)+("u128" if n>=0 else "i128")+" as "+ty+")"
    return "("+str(n)+ty+")"


def conjunction(terms):
    return " && ".join("("+v+")" for v in terms) or "true"


def disjunction(axis,vals):
    return "("+" || ".join("("+axis.term+" == "+literal(n,axis.ty)+")" for n in vals)+")"


def prove(expr,solver):
    return "assert("+expr+")"+(" by("+solver+");" if solver else ";")


def solvers(axis):
    return ("nonlinear_arith","") if axis.ty in ("int","nat") else ("bit_vector","")


def implication(conditions,goal):
    return "("+conjunction(conditions)+") ==> ({ "+goal+" })"


def cover(axis,vals,solver):
    return prove(implication(axis.unary,disjunction(axis,vals)),solver)


def scratch(raw,target,body):
    n=next(n for n in j.p.rep.walk(target.node) if n.type=="ensures_clause")
    src=joined.local.patch(raw,target,body,"").encode()
    return (src[:n.start_byte]+b"ensures true,\n"+src[n.end_byte:]).decode()


def partition(axis,vals,cover_solver,leaf_solver,context):
    leaves={}
    for n in vals:
        value=literal(n,axis.ty)
        subgoal=substitute(axis.goal,axis.key,value)
        facts=[substitute(x,axis.key,value) for x in context]
        leaves[n]=prove(axis.term+" == "+value,"")+"\n"+prove(implication(facts,subgoal),leaf_solver)+"\n"+prove(axis.goal,"")
    def tree(items):
        if len(items)==1:
            return leaves[items[0]]
        mid=len(items)//2
        return "if "+disjunction(axis,items[:mid])+" {\n"+tree(items[:mid])+"\n} else {\n"+tree(items[mid:])+"\n}"
    return axis.bind(cover(axis,vals,cover_solver)+"\n"+tree(vals))
