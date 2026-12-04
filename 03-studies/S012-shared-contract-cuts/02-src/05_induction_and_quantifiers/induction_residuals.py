"""Compute and discharge the base, recursive domain, and post-call induction obligations."""
from dataclasses import dataclass, replace
from itertools import islice
import re

import ranked_contract_step as rank
import trigger_preserving_factor as quantified

p = rank.p


@dataclass
class Shape:
    edge: rank.Edge
    setup: str
    before: str
    after: str
    obligations: dict


def guarded(target, edge):
    additions=[]
    for n in rank.clauses(target,"requires"):
        # Synthesize only quantifier-free bounds that actually mention a changed argument.
        if not (rank.contracts.words(n.text.decode()) & dict(edge.changes).keys()):
            continue
        for sub in conjuncts(n):
            raw=sub.text.decode()
            if len(raw)>190 or not re.search(r"(?<![<>=])(?:<=|>=|<|>)(?![<>=])",raw):
                continue
            if re.search(r"\b(?:forall|exists|choose)\b|[|{}#]",raw):
                continue
            if rank.contracts.symbols(raw)-{"len"}:
                continue
            expr=rank.render(sub,dict(edge.changes))
            if expr!=raw and expr not in additions:
                additions.append(expr)
    if not additions:
        return edge
    return replace(edge,guard=" && ".join("("+g+")" for g in (edge.guard,*additions[:3])))


def conjuncts(n):
    pair=p.binary(n,"&&")
    if pair:
        yield from conjuncts(pair[0])
        yield from conjuncts(pair[1])
    else:
        yield n


def assertions(forms):
    return "\n".join("assert({ "+v+" });" for v in forms)


def transport(target, edge, required):
    result=[]
    env=rank.aliases(target,edge)
    for raw in required:
        head=quantified.quantified_head(raw)
        if not head:
            continue
        facts=[]
        for name,expr in edge.changes:
            op=re.fullmatch(re.escape(name)+r"\.(drop_first|drop_last)\(\)",expr)
            if not op:
                continue
            alias=env[name]
            for ind in re.findall(r"\b"+re.escape(alias)+r"\s*\[\s*(\w+)\s*\]",raw):
                offset=ind+" + 1" if op[1]=="drop_first" else ind
                facts.append(f"assert({alias}[{ind}] == {name}[{offset}]);")
        result.append(head+"\n"+"\n".join(dict.fromkeys(facts))+"\n}")
    return "\n".join(result)


def unfolded(cat,target,edge):
    names=set().union(*(rank.contracts.symbols(n.text.decode()) for n in rank.clauses(target,"ensures")))
    paths=[edge.unfold] if edge.unfold else []
    for name in sorted(names):
        found=[d for d in cat.byname.get(name,()) if d.mode=="spec" and rank.clauses(d,"decreases")]
        if len(found)!=1:
            continue
        d=found[0]
        path=rank.frames.laws.std_path(cat,d) if d.library else rank.frames.induction_space.reveal_path(cat,d,target)
        if path and path not in paths:
            paths.append(path)
    return "\n".join("reveal_with_fuel("+path+", 2);" for path in paths[:3])


def make_shape(cat,target,edge):
    lets,_,required,posts=rank.components(target,edge)
    goal=[n.text.decode() for n in rank.clauses(target,"ensures")]
    setup=unfolded(cat,target,edge)
    before=transport(target,edge,required)
    after=[]
    for n in rank.clauses(target,"ensures"):
        eq=p.binary(n,"==")
        if eq and any(ty.startswith(("Seq<","Set<","Map<")) for ty in target.params.values()):
            after.append("assert("+eq[0].text.decode()+" =~= "+eq[1].text.decode()+");")
    bind="\n".join(lets)
    ih=" && ".join("({ "+v+" })" for v in posts)
    obligations=dict(base=f"if !({edge.guard}) {{\n{assertions(goal)}\n}}",
            before=f"if {edge.guard} {{\n{bind}\n{before}\n{assertions(required)}\n}}" if required else "",
            after=f"if {edge.guard} {{\n{bind}\nif {ih} {{\n{assertions(goal)}\n}}\n}}")
    return Shape(edge,setup,before,"\n".join(after),obligations)


def candidates(target,shape,slots):
    # All generated facts are optional; fragments chosen by the model retain their lexical scope.
    seen=set()
    for defaults,ext in ((True,False),(True,True),(False,False),(False,True)):
        filled=dict(slots)
        if defaults:
            filled["shared"]="\n".join(filter(None,(shape.setup,filled.get("shared",""))))
            filled["before"]="\n".join(filter(None,(shape.before,filled.get("before",""))))
        if ext and shape.after:
            filled["after"]="\n".join(filter(None,(filled.get("after",""),shape.after)))
        plan=rank.compile_plan(target,shape.edge,filled,False,False)
        if plan not in seen:
            seen.add(plan)
            yield plan


def card(search,shape,missing):
    target=search.target
    edge=shape.edge
    lets,call,required,posts=rank.components(target,edge)
    names=tuple(n for n in ("base","before","after") if n in missing)
    header=search.raw[target.node.start_byte:p.arg(target.node,"body").start_byte].decode()
    facts=" ".join(n.text.decode() for n in rank.clauses(target,"requires"))
    goal=" ".join(n.text.decode() for n in rank.clauses(target,"ensures"))
    relations=rank.contracts.Relations(search)
    rules,defs=relations.slice(goal,facts,edge.unfold,"")
    context=[]
    for line in [*rank.context(search.cat,target),*defs,*rules]:
        if line not in context and len(line)+sum(map(len,context))<=3500:
            context.append(line)
    rows=[header, "Recursive branch: "+edge.guard,*lets,
          "Program supplies "+call+" with decreases "+edge.rank, shape.setup]
    if "before" in names:
        rows+=["before: establish these recursive-call premises", *required,shape.before]
    if "after" in names:
        rows+=["after: the recursive call gives",*posts,"Finish the original ensures on this branch."]
    if "base" in names:
        rows+=["base: finish the original ensures under !("+edge.guard+")."]
    # Explicit wire format; with one open slot even an ordinary Rust code fence is sufficient.
    fence=chr(96)*3
    example="\n".join(fence+name+"\n// local Verus statements\n"+fence for name in names)
    return "\n".join(["Fill the open slots of a checked induction skeleton. Do not repeat the recursive call. Use the bound variables exactly as shown. Return this format:",example,*filter(None,rows),*context])


def decode(text, missing):
    sections=rank.contracts.engine.local.sections(text or "")
    slots={k:v for k,v in sections.items() if k in ("base","before","after","shared") and v}
    if not slots and len(missing)==1:
        code=next((v for k,v in sections.items() if k in ("rust","verus","") and v),"")
        if code:
            slots[next(iter(missing))]=code
    if not slots or any(len(v)>4200 or rank.contracts.engine.local.clean_stmts(v) is None for v in slots.values()):
        return {}
    return slots
