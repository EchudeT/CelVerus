"""Infer a bounded conjunction at a loop cutpoint or a quantified return contract."""
from dataclasses import dataclass
import json
import re

import diagnostic_subsets
import range_prefix as rp
import spec_projection
from copy import copy

a, pre, origins = rp.a, rp.pre, rp.origins
arg, txt = rp.arg, rp.txt


def compact(node):
    return " ".join(txt(node).split())


def distinct(values):
    return list(dict.fromkeys(v for v in values if v))


def overlaps(left, right):
    return len(a.logic.words(left) & a.logic.words(right))


def usable(value):
    return isinstance(value, str) and len(value) <= 440 and a.logic.expression(value)


def output_goals(search, verdict):
    goals = a.j.clauses(search.target, "ensures")
    spans = list(diagnostic_subsets.diagnostic_spans(verdict["issues"]))
    failed = [q for q in goals if any(q.start_byte <= lo < q.end_byte for lo, _ in spans)]
    return goals, failed


def quantified(search, goal):
    node = goal
    if node.type == "call_expression":
        instance = spec_projection.instance(search, search.target, node)
        if instance is None:
            return
        _, leaf, env = instance
        try:
            node = a.logic.fs.node(pre.substitute(leaf, env))
        except ValueError:
            return
    if node is None or node.type != "quantifier_expression" or not node.text.startswith(b"forall"):
        return
    params = next((c for c in node.named_children if c.type == "closure_parameters"), None)
    body = arg(node, "body")
    if params is None or body is None:
        return
    bindings = a.j.sr.parameters(params)
    sides = rp.j.p.binary(body, "==>")
    if len(bindings) != 1 or not sides:
        return
    key, ty = next(iter(bindings.items()))
    if ty:
        guard, claim = (re.sub(r"#\s*\[\s*trigger\s*\]\s*", "", compact(n)) for n in sides)
        return key, ty, guard, claim


@dataclass
class Exit:
    point: int
    goal: str
    binder: tuple
    guards: list
    cases: list

    def source(self, search, case="", hints=()):
        key, ty, guard, claim = self.binder
        inner = "\n".join("assert("+v+");" for v in hints)
        if case:
            inner = "if "+case+" { } else {\n"+inner+"\n}"
        code = "\n".join("assert("+q+");" for q in self.guards)
        code += "\nassert forall |"+key+": "+ty+"| "+guard+" implies "+claim+" by {\n"+inner+"\n}\n"
        if search.target.mode == "exec":
            code = "proof {\n"+code+"}\n"
        return (search.raw[:self.point]+code.encode()+search.raw[self.point:]).decode()


def exit_plan(search, goals, failed):
    block = arg(search.target.node, "body")
    if block is None:
        return
    stmts = [n for n in block.named_children if n.type not in a.SKIP]
    # The closing brace is a unit-valued exit only for a semicolon or an empty body.
    if stmts and not stmts[-1].text.rstrip().endswith(b";"):
        return
    for goal in failed:
        binder = quantified(search, goal)
        if binder is None:
            continue
        key, _, guard, _ = binder
        peers = [q for q in goals if q not in failed and usable(compact(q))
                 and overlaps(compact(q), guard)]
        peers.sort(key=lambda q:-overlaps(compact(q), guard))
        pivots = []
        for q in peers[:3]:
            for n in a.walk(q):
                if n.type != "call_expression":
                    continue
                args = arg(n,"arguments")
                for value in args.named_children if args else ():
                    term = compact(value)
                    if len(term)<=90 and a.logic.words(term) & search.target.params.keys() and usable(term):
                        pivots.append(key+" == ("+term+")")
        return Exit(block.end_byte-1,compact(goal),binder,[compact(q) for q in peers[:2]],distinct(pivots)[:4])


def entry_hint(plan, search):
    key, _, guard, _ = plan.binder
    if "self" not in a.logic.words(guard):
        return ""
    expr = a.logic.fs.node(guard)
    if expr is None:
        return ""
    try:
        old_guard = pre.substitute(expr, {"self":"old(self)"})
    except ValueError:
        return ""
    # Instantiate a genuine old-state premise only for a matching receiver predicate.
    if any(re.sub(r"\s+", "",compact(q)).replace("old(self)", "self")==re.sub(r"\s+", "",plan.goal)
           for q in a.j.clauses(search.target,"requires")):
        return old_guard
    return ""


def local_exit(search, goals, failed, check, request, rec, witness=None):
    """Scope one residual postcondition at normal return; try a cut and a case in that scope."""
    if not failed:
        return False
    body=arg(search.target.node,"body")
    statements=[n for n in body.named_children if n.type not in a.SKIP] if body is not None else []
    tail=pre.unwrap_stmt(statements[-1]) if statements else None
    point=body.end_byte-1
    result=origins.result_name(search.target)
    env={}
    if tail is not None and not statements[-1].text.rstrip().endswith(b";"):
        if tail.type=="return_expression":
            value=next(iter(tail.named_children),None)
        else:
            value=tail
        if value is None or value.type not in ("identifier","self","field_expression","integer_literal","boolean_literal"):
            return False
        point=statements[-1].start_byte
        if result:
            env[result]=txt(value)
    elif result and any(result in a.logic.words(compact(q)) for q in failed):
        return False
    try:
        goal=pre.substitute(failed[0],env)
        peers=[pre.substitute(q,env) for q in goals if q not in failed]
    except ValueError:
        return False
    if not usable(goal):
        return False
    relevant=lambda items: sorted(distinct(v for v in items if usable(v) and overlaps(v,goal)),
                                  key=lambda v:-overlaps(v,goal))[:3]
    peers=relevant(peers)
    given=relevant([compact(q) for q in a.j.clauses(search.target,"requires")])
    # No binder or coordinated edit is required of the model. The sequent remains
    # local even when the source is a large extracted repository.
    implication=rp.j.p.binary(a.logic.fs.node(goal),"==>")
    guard,leaf=(map(compact,implication) if implication else ("",goal))
    rec["observation"]=dict(site="postcondition",candidates=len(peers)+1,eliminated=0)
    def source(step,include_peers):
        code="\n".join("assert("+q+");" for q in peers) if include_peers else ""
        if guard:
            code+="\nif "+guard+" {\n"+step+"\nassert("+leaf+");\n}"
        else:
            code+="\nassert("+goal+") by {\n"+step+"\n}"
        if search.target.mode=="exec":
            code="proof {\n"+code+"\n}"
        raw=search.raw
        raw=raw[:point]+("\n"+code+"\n").encode()+raw[point:]
        if witness is not None:
            hole,value=witness
            if hole.end_byte>point:
                return None
            raw=raw[:hole.start_byte]+value.encode()+raw[hole.end_byte:]
        return raw.decode()
    if check(source("",True),["program","postcondition"]):
        rec["stage"]="program"
        return True
    if not (peers or given or guard or witness):
        return False
    info=dict(slot="one intermediate assertion or case distinction for this goal",
              wanted=leaf,available=distinct([guard,*peers,*given])[:5])
    if witness:
        info["returned_value"]=witness[1]
    nearby=[compact(n) for n in statements if n.end_byte<=point and len(n.text)<=200]
    info["last_step"]=nearby[-1:] if not witness else []
    definitions=[]
    for n in a.walk(failed[0]):
        if n.type!="call_expression":
            continue
        item=spec_projection.instance(search,search.target,n)
        if item:
            _,value,params=item
            try:
                expansion=pre.substitute(value,{**params})
            except ValueError:
                continue
            if len(expansion)<=350:
                definitions.append((overlaps(compact(n),leaf),compact(n),expansion))
    if definitions:
        _,term,expansion=max(definitions,key=lambda item:(item[0],-len(item[2])))
        info["definition"]={term:expansion}
    expr=relation(request,info)
    if expr:
        for step in ("assert("+expr+");","if "+expr+" { assert("+leaf+"); } else { assert("+leaf+"); }"):
            for context in ([True,False] if peers else [True]):
                if check(source(step,context),["model","postcondition"]):
                    rec["stage"]="model"
                    return True
    return True


def loop_plan(search, goals):
    for traversal in rp.traversals(search):
        defs = origins.visible_definitions(search,traversal.loop)
        if traversal.end not in defs:
            continue
        bound = compact(defs[traversal.end])
        progress = []
        terminal = set()
        for q in goals:
            if txt(arg(q,"operator"))!="==":
                continue
            l, r = arg(q,"left"), arg(q,"right")
            for value, zero in ((l,r),(r,l)):
                if compact(zero)=="0" and value.type in ("call_expression","field_expression") and overlaps(bound,compact(value))>=2:
                    progress.append("("+compact(value)+") as int + "+traversal.cursor+" as int == "+traversal.end+" as int")
                    terminal.add(q)
        if not progress:
            continue
        frames = [compact(q) for q in goals if q not in terminal]
        entry,_ = rp.stable_frame(search,traversal)
        facts = [q for q in distinct([*progress,*frames,*entry]) if usable(q)]
        if facts:
            header = pre.loops.analyze(search,[],selected=traversal.loop)
            return traversal, header, facts[:12], bound


def callee_slice(search, traversal, focus):
    body = arg(traversal.loop, "body")
    items = []
    for n in pre.loops.own_nodes(body):
        if n.type!="call_expression":
            continue
        name, actuals = pre.call_parts(n)
        fn = arg(n,"function")
        choices = [d for d in search.cat.byname.get(name,()) if not d.library and d.mode in ("exec","proof")
                   and len(d.params)==len(actuals) and ("self" in d.params)==(fn.type=="field_expression")]
        if len(choices)!=1:
            continue
        d, = choices
        for q in a.j.clauses(d,"ensures"):
            v=compact(q)
            if len(v)<=480 and overlaps(v,focus)>=2:
                items.append((overlaps(v,focus),dict(call=compact(n),arguments=dict(zip(d.params,map(compact,actuals))),ensures=v)))
    items.sort(key=lambda item:-item[0])
    return [v for _,v in items[:2]]


def relation(request, info):
    prompt = ('Give one Verus Boolean expression for the indicated slot. Use the names in the card. '
              'Return exactly {"relation":"..."}.\n'+json.dumps(info,ensure_ascii=False))
    answer = request(prompt,"observation",90)
    try:
        obj = json.loads(answer.strip().removeprefix(chr(96)*3+"json").removesuffix(chr(96)*3).strip())
    except ValueError:
        return ""
    v = obj.get("relation") if isinstance(obj,dict) else None
    return v.strip() if usable(v) else ""


def narrow(search, header, facts, check, trace):
    """Remove only conjectures touched by a native diagnostic inside the inserted header."""
    for _ in range(3):
        if not facts:
            break
        source = pre.loops.materialize(search,header,formulas=facts)
        if source is None:
            break
        report = {}
        if check(source,["program","observation_frame",str(len(facts))],report):
            return facts,True
        mark = source.encode().find((",\n".join(facts)+",\n").encode(),header.loop.start_byte)
        if mark<0 or not report.get("issues"):
            break
        spans=list(diagnostic_subsets.diagnostic_spans(report["issues"]))
        kept=[]
        for fact in facts:
            end=mark+len(fact.encode())
            if not any(mark<=lo<end or mark<hi<=end for lo,hi in spans):
                kept.append(fact)
            mark=end+2
        if kept==facts:
            break
        trace["eliminated"]+=len(facts)-len(kept)
        facts=kept
    return facts,False


def value_slot(search, goals, failed):
    """Follow the tail value to a single erased initializer and project its required value."""
    body=arg(search.target.node,"body")
    children=[pre.unwrap_stmt(n) for n in body.named_children if n.type not in a.SKIP] if body else []
    result=origins.result_name(search.target)
    if not result or not children:
        return
    tail=children[-1]
    slots=[]
    for n in children[:-1]:
        if n.type!="let_declaration":
            continue
        name,init=arg(n,"pattern"),arg(n,"value")
        if not name or not init or name.type!="identifier" or txt(name) not in a.logic.words(txt(tail)):
            continue
        holes=[c for c in a.walk(init) if c.type=="call_expression" and pre.call_parts(c)==("arbitrary",[])]
        if len(holes)==1 and (search.target.mode=="proof" or
              (init.type=="call_expression" and pre.call_parts(init)[0]=="Ghost")):
            slots.append((txt(name),holes[0]))
    if len(slots)!=1:
        return
    name,hole=slots[0]
    exact=[]
    if txt(tail)==name:
        for q in goals:
            if txt(arg(q,"operator"))=="==":
                l,r=arg(q,"left"),arg(q,"right")
                for lhs,rhs in ((l,r),(r,l)):
                    if txt(lhs)==result and result not in a.logic.words(txt(rhs)) and usable(compact(rhs)):
                        exact.append(compact(rhs))
    projected=[]
    if tail.type=="struct_expression" and search.target.result in ("Self",search.target.owner):
        proxy=copy(search.target)
        proxy.params={**search.target.params,result:search.target.owner}
        def expand(q,depth):
            for n in a.walk(q):
                if n.type!="call_expression" or depth>2:
                    continue
                instance=spec_projection.instance(search,proxy,n)
                if not instance:
                    continue
                _,leaf,env=instance
                try:
                    term=pre.substitute(leaf,env)
                except ValueError:
                    continue
                if len(term)<=600 and term not in projected:
                    projected.append(term)
                    parsed=a.logic.fs.node(term)
                    if parsed is not None:
                        expand(parsed,depth+1)
        for goal in failed:
            expand(goal,0)
    if exact or projected:
        return hole,exact,projected,name,tail


def try_value(search, goals, failed, check, request, rec, generic_exit):
    plan=value_slot(search,goals,failed)
    if not plan:
        return False
    hole,exact,projected,name,tail=plan
    rec["observation"]=dict(site="value",candidates=len(exact),projections=len(projected),eliminated=0)
    def fill(value):
        return (search.raw[:hole.start_byte]+value.encode()+search.raw[hole.end_byte:]).decode()
    for value in exact:
        if check(fill(value),["program","return_equation"]):
            rec["stage"]="program"
            return True
    if not projected:
        result=origins.result_name(search.target)
        remaining=[q for q in failed if not (txt(arg(q,"operator"))=="==" and
                   result in (txt(arg(q,"left")),txt(arg(q,"right"))) and
                   any(compact(arg(q,k)) in exact for k in ("left","right")))]
        return bool(generic_exit and exact and remaining and local_exit(search,goals,remaining,check,request,rec,(hole,exact[0])))
    info=dict(slot=name,returned=compact(tail),result=origins.result_name(search.target),
              variables=search.target.params,required=projected[:5])
    prompt=('Give only the inner ghost initializer expression for the slot, as {"value":"..."}. '
            'The program supplies the Ghost wrapper and return expression.\n'+json.dumps(info))
    reply=request(prompt,"observation_value",90)
    try:
        obj=json.loads(reply.strip().removeprefix(chr(96)*3+"json").removesuffix(chr(96)*3).strip())
    except ValueError:
        return True
    value=obj.get("value") if isinstance(obj,dict) else None
    if usable(value) and check(fill(value),["model","ghost_value"]):
        rec["stage"]="model"
    return True


def run(search, verdict, check, request, rec, *, generic_exit=True, grounded_cases=False):
    goals, failed = output_goals(search,verdict)
    if try_value(search,goals,failed,check,request,rec,generic_exit):
        return True
    loop = loop_plan(search,goals)
    if loop:
        traversal,header,facts,bound = loop
        trace=rec["observation"]=dict(site="loop",candidates=len(facts),eliminated=0)
        kept,won=narrow(search,header,facts,check,trace)
        if won:
            rec["stage"]="program"
            return True
        subgoal=facts[0]
        info=dict(slot="loop invariant connecting the progress relation to the call contract",
                  required=subgoal,range_bound={traversal.end:bound},
                  loop_body=txt(arg(traversal.loop,"body"))[:440],contracts=callee_slice(search,traversal,subgoal),
                  retained=kept[:4])
        r=relation(request,info)
        if r:
            for group in (distinct([r,subgoal,*kept]),distinct([r,*kept]),[r]):
                if check(pre.loops.materialize(search,header,formulas=group),["model","observation_frame"]):
                    rec["stage"]="model"
                    break
        return True
    plan=exit_plan(search,goals,failed)
    if not plan:
        if not generic_exit or pre.loops.loops(search.target):
            return False
        return local_exit(search,goals,failed,check,request,rec)
    trace=rec["observation"]=dict(site="exit",candidates=1+len(plan.cases),eliminated=0)
    hint=entry_hint(plan,search)
    for case in ["",*plan.cases]:
        if check(plan.source(search,case,[hint] if case and hint else ()),["program","quantified_exit"]):
            rec["stage"]="program"
            return True
    key,ty,guard,claim=plan.binder
    if grounded_cases and not plan.cases:
        return False
    info=dict(slot="case split on the quantified key that separates changed from preserved entries",
              variable={key:ty},given=guard,wanted=claim,updates=plan.guards)
    case=relation(request,info)
    if case and check(plan.source(search,case,[hint] if hint else ()),["model","quantified_exit"]):
        rec["stage"]="model"
    return True
