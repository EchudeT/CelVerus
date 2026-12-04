"""Restrict a quantified contract to the visited indices of a native range traversal."""
from dataclasses import dataclass
import json
import re

import call_premises as cp
import loop_exit_requirements as exits
import producer_join as origins
import interface_specialization as specs

a, pre = cp.a, cp.pre
arg, txt = cp.arg, cp.txt
j = origins.join.j


@dataclass
class Traversal:
    loop: object
    cursor: str
    end: str


def traversals(search):
    for loop in pre.loops.loops(search.target):
        if loop.type=="for_expression":
            collection, pat = arg(loop,"value"), arg(loop,"pattern")
            if collection is None or collection.type!="range_expression" or pat is None or pat.type!="identifier":
                continue
            bounds = [n for n in collection.named_children if n.type not in a.SKIP]
            if len(bounds)!=2 or not any(c.type==".." for c in collection.children):
                continue
            between=search.raw[pat.end_byte:collection.start_byte].decode()
            if not re.fullmatch(r"\s*in\s*(?:[A-Za-z_]\w*\s*:\s*)?",between):
                continue
            # vstd RangeGhostIterator::ghost_peek_next returns Some(cur), including at exit.
            yield Traversal(loop, txt(pat), txt(bounds[1]))
        elif loop.type=="while_expression":
            test=arg(loop,"condition")
            if test is None or txt(arg(test,"operator"))!="<":
                continue
            left,right=arg(test,"left"),arg(test,"right")
            if left is None or left.type!="identifier":
                continue
            cursor=txt(left)
            yield Traversal(loop,cursor,txt(right))


def forall_body(search, node, depth=0):
    node=j.p.unwrap(node)
    if node.type=="quantifier_expression" and node.text.lstrip().startswith(b"forall"):
        yield node
    elif depth<2 and node.type=="call_expression":
        name, actuals=pre.call_parts(node)
        decls=[d for d in search.cat.byname.get(name,()) if not d.library and d.mode=="spec"
               and len(d.params)==len(actuals) and specs.simple(d) is not None]
        if len(decls)!=1:
            return
        d,=decls
        block=arg(d.node,"body")
        if d.module!=search.target.module and b"open" not in d.node.text[:block.start_byte-d.node.start_byte].split():
            return
        try:
            value=pre.substitute(specs.simple(d),dict(zip(d.params,map(txt,actuals))))
        except ValueError:
            return
        expanded=j.fs.node(value)
        if expanded is not None and len(value)<1800:
            yield from forall_body(search,expanded,depth+1)
    elif node.type=="big_and_expression" or txt(arg(node,"operator"))=="&&":
        for part in (n for n in node.named_children if n.type not in a.SKIP):
            yield from forall_body(search,part,depth)


def stable_frame(search, traversal):
    loop=traversal.loop
    scope=pre.scope_at(search,loop)
    body=arg(loop,"body")
    writes=set()
    for n in a.walk(body):
        if n.type in ("assignment_expression","compound_assignment_expr"):
            writes.update(a.logic.words(txt(arg(n,"left"))))
        elif n.type=="reference_expression" and re.match(r"&\s*mut\b",txt(n)):
            writes.update(a.logic.words(txt(n)))
    def stable(code):
        return len(code)<=340 and not a.logic.words(code)&writes and not re.search(r"\bold\s*\(",code)
    entry=[txt(q) for q in a.j.clauses(search.target,"requires") if stable(txt(q))]
    aliases=[]
    body_words=a.logic.words(txt(body))
    for name,value in origins.visible_definitions(search,loop).items():
        if name not in body_words or name in writes or not stable(txt(value)):
            continue
        try:
            rhs=pre.spec_value(value,search,scope,{})
        except ValueError:
            continue
        equation=name+" == ("+rhs+")"
        if len(equation)<=320 and a.logic.expression(equation):
            aliases.append(equation)
    return entry[:8],aliases[:4]


@dataclass
class Plan:
    traversal: Traversal
    header: object
    prefix: str
    predicate: str
    instance: str
    early: tuple
    frame: tuple

    def source(self, search, extra=(), statements=""):
        facts=list(dict.fromkeys([*self.frame,self.prefix,*extra]))
        src=pre.loops.materialize(search,self.header,formulas=facts)
        if not src:
            return None
        raw=src.encode()
        delta=len(raw)-len(search.raw)
        for node in reversed(self.early):
            pos=node.start_byte+delta
            proof="if "+self.predicate+" { assert("+self.instance+"); }"
            if statements:
                proof=statements+"\n"+proof
            raw=raw[:pos]+("\nproof { "+proof+" }\n").encode()+raw[pos:]
        return raw.decode()


def plans(search):
    target=search.target
    if target.mode!="exec":
        return
    goals=a.j.clauses(target,"ensures")
    result=origins.result_name(target)
    for t in traversals(search):
        suffix=exits.continuation(target,t.loop)
        if suffix is None:
            continue
        normal=pre.unwrap_stmt(suffix[-1]) if suffix else None
        if normal is not None and normal.type=="return_expression":
            normal=next(iter(normal.named_children),None)
        early=[n for n in pre.loops.own_nodes(arg(t.loop,"body")) if n.type=="return_expression"]
        for goal in goals:
            pred=goal
            if result and txt(arg(goal,"operator")) in ("==","<==>"):
                left,right=arg(goal,"left"),arg(goal,"right")
                if txt(normal)=="true" and result in (txt(left),txt(right)):
                    pred=right if txt(left)==result else left
            for q in forall_body(search,pred):
                params=next((n for n in q.named_children if n.type=="closure_parameters"),None)
                bind=a.j.sr.parameters(params) if params else {}
                if len(bind)!=1:
                    continue
                idx,ty=next(iter(bind.items()))
                if ty not in ("int","nat","usize","u8","u16","u32","u64","u128"):
                    continue
                implication=j.p.binary(arg(q,"body"),"==>")
                if not implication:
                    continue
                guard, consequent=implication
                if idx not in a.logic.words(txt(guard)) or not any(
                    j.form(n)==j.normalized(t.end) for n in j.subterms(guard)):
                    continue
                fresh = "proof_index"
                while re.search(r"\b"+fresh+r"\b", search.original):
                    fresh += "_"
                try:
                    bounds=pre.substitute(guard,{idx:fresh})
                    claim=pre.substitute(consequent,{idx:fresh})
                except ValueError:
                    continue
                prefix="forall|"+fresh+": "+ty+"| #![auto] ("+bounds+") && "+fresh+" < ("+t.cursor+") ==> ("+claim+")"
                if not a.logic.expression(prefix) or len(prefix)>650:
                    continue
                try:
                    step=pre.substitute(consequent,{idx:t.cursor+" as "+ty})
                except ValueError:
                    continue
                frame,aliases=stable_frame(search,t)
                header=pre.loops.analyze(search,[],selected=t.loop)
                if header.bound:
                    frame.append(header.bound)
                sites=tuple(n for n in early if txt(n).strip()=="return false" and n.parent.type in ("block","expression_statement"))
                yield Plan(t,header,prefix,txt(pred),step,sites,tuple([*frame,*aliases]))


def run(search,plan,check,request,rec):
    rec["prefix_projection"]=dict(early=len(plan.early),frame=len(plan.frame))
    feedback={}
    if check(plan.source(search),["program","range_prefix"],feedback):
        rec["stage"]="program"
        return True
    if not feedback.get("count"):
        return False
    # The frame and quantified assertion are selected by the program. Ask only for a one-index bridge.
    body=arg(plan.traversal.loop,"body")
    tests=[txt(arg(n,"condition")) for n in pre.loops.own_nodes(body) if n.type=="if_expression"]
    if not tests:
        return False
    info=dict(current=plan.traversal.cursor,observed=tests[:2],wanted=plan.instance,frame=plan.frame,
              diagnostics=list(dict.fromkeys(i["message"] for i in feedback["issues"]))[:3])
    contracts=[]
    for n in pre.loops.own_nodes(body):
        if n.type=="call_expression" and (d:=origins.producer(search,n,pre.scope_at(search,n))) is not None:
            posts=[txt(q) for q in a.j.clauses(d,"ensures") if len(q.text)<210]
            if posts:
                contracts.append(dict(call=txt(n),result=origins.result_name(d),ensures=posts[:1]))
    info["observations"]=contracts[:3]
    prompt=('Connect the current loop observation to the one-index claim. Return JSON with optional '
            '"invariant" (one additional stable relation) and "proof" (local Verus statements before the early return).\n')
    reply=request(prompt+json.dumps(info),"range_prefix",100)
    try:
        result=json.loads(reply.strip().removeprefix("```json").removesuffix("```").strip())
    except ValueError:
        return True
    if not isinstance(result,dict):
        return True
    inv,proof=result.get("invariant",""),result.get("proof","")
    terms=[inv] if isinstance(inv,str) and inv and len(inv)<=450 and a.logic.expression(inv) else []
    safe=a.logic.clean_stmts(proof) if isinstance(proof,str) and len(proof)<1000 else None
    for i,p in ((terms,safe),(terms,""),([],safe)):
        if (i or p) and check(plan.source(search,i,p or ""),["model","range_prefix"]):
            rec["stage"]="model"
            break
    return True
