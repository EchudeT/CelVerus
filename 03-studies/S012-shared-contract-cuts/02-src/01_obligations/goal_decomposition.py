"""Open a reported postcondition at its return site and prove one residual sequent in its binder scope."""
from dataclasses import dataclass
import json
import re
from types import SimpleNamespace

import call_premise_rules as rules
import diagnostic_subsets
import guarded_induction as guard
import observation_inference as obs
import spec_projection

a,pre,arg,txt=obs.a,obs.pre,obs.arg,obs.txt


@dataclass(frozen=True)
class Leaf:
    context: tuple
    claim: str

    def formula(self):
        value=self.claim
        for kind,part in reversed(self.context):
            value=("("+part+") ==> ("+value+")") if kind=="if" else ("forall"+part+" ("+value+")")
        return value

    def statement(self,step=""):
        # Introduce all binders and conditions before a model step can refer to them.
        code=("assert("+self.claim+") by {\n"+step+"\n}") if step else ("assert("+self.claim+");")
        suffix=self.claim
        for kind,part in reversed(self.context):
            if kind=="if":
                code="if "+part+" {\n"+code+"\n}"
                suffix="("+part+") ==> ("+suffix+")"
            else:
                node=a.logic.fs.node(suffix)
                pair=guard.p.binary(node,"==>") if node is not None else None
                target=(txt(pair[0])+" implies "+txt(pair[1])) if pair else suffix
                code="assert forall "+part+" "+target+" by {\n"+code+"\n}"
                suffix="forall"+part+" ("+suffix+")"
        return code


def children(search,leaf):
    root=a.logic.fs.node(leaf.claim)
    if root is None:
        return []
    def visit(n,ctx,opened):
        n=guard.p.unwrap(n)
        if n.type=="call_expression" and not opened:
            instance=spec_projection.instance(search,search.target,n)
            if instance and instance[0].result=="bool":
                _,value,env=instance
                try:
                    expanded=a.logic.fs.node(pre.substitute(value,env))
                except ValueError:
                    expanded=None
                if expanded is not None:
                    yield from visit(expanded,ctx,True)
                    return
        parts=list(guard.conjuncts(n))
        if len(parts)>1:
            for part in parts:
                yield from visit(part,ctx,opened)
            return
        pair=guard.p.binary(n,"==>")
        if pair:
            yield from visit(pair[1],ctx+(("if",txt(pair[0])),),opened)
            return
        if n.type=="quantifier_expression" and n.text.lstrip().startswith(b"forall"):
            params=next((c for c in n.named_children if c.type=="closure_parameters"),None)
            body=arg(n,"body")
            if params is not None and body is not None:
                yield from visit(body,ctx+(("forall",txt(params)),),opened)
                return
        # Triggers belong to their original quantified formula. Verus infers a trigger for the local instance.
        claim=re.sub(r"#\s*\[\s*trigger\s*\]\s*","",txt(n))
        yield Leaf(ctx,claim)
    leaves=list(dict.fromkeys(visit(root,leaf.context,False)))
    return leaves if leaves!=[leaf] and len(leaves)<=12 and all(len(c.formula())<=800 for c in leaves) else []


def exit_sites(search,verdict):
    """Use the exit and failed postcondition identified in the same Verus diagnostic."""
    t=search.target
    body=arg(t.node,"body")
    goals=a.j.clauses(t,"ensures")
    result=obs.origins.result_name(t)
    sites={}
    for problem in verdict["issues"]:
        spans=[sp for sp in problem["spans"] if sp["file_name"].replace("\\","/").endswith("candidate.rs")]
        post=next((q for q in goals if any(sp.get("label")=="failed this postcondition" and
                       q.start_byte<=sp["byte_start"]<q.end_byte for sp in spans)),None)
        if post is None:
            continue
        span=next((sp for sp in spans if sp.get("label")=="at this exit" and
                   body.start_byte<=sp["byte_start"]<=body.end_byte),None)
        at_end=any(sp.get("label")=="at the end of the function body" for sp in spans)
        if span is None and not at_end:
            continue
        pos=span["byte_start"] if span else body.end_byte-1
        node=body.descendant_for_byte_range(pos,min(pos+1,body.end_byte))
        ancestor=node
        while ancestor!=body and ancestor.type!="return_expression":
            ancestor=ancestor.parent
        if ancestor.type=="return_expression":
            statement=ancestor
            while statement.parent and statement.parent.type=="expression_statement":
                statement=statement.parent
            if not statement.parent or statement.parent.type!="block":
                continue
            at=statement.start_byte
            value=next(iter(ancestor.named_children),None)
        else:
            statements=[n for n in body.named_children if n.type not in a.SKIP]
            value=pre.unwrap_stmt(statements[-1]) if statements and not statements[-1].text.rstrip().endswith(b";") else None
            # If the diagnostic is inside a nested block, it may be a distinct implicit return.
            if value is not None and not (value.start_byte<=pos<value.end_byte or pos in (body.start_byte,body.end_byte-1)):
                continue
            at=statements[-1].start_byte if value is not None else body.end_byte-1
        env={}
        if result and result in a.logic.words(txt(post)):
            if value is None or value.type not in ("identifier","self","field_expression","boolean_literal","integer_literal"):
                continue
            env[result]=txt(value)
        try:
            claim=pre.substitute(post,env)
        except ValueError:
            continue
        root=Leaf((),claim)
        parts=children(search,root)
        if parts:
            sites.setdefault(at,[]).extend(parts)
    return [(at,list(dict.fromkeys(ls))[:12]) for at,ls in sites.items()]


def render(search,at,leaves,steps=None):
    code=bytearray(b"\nproof {\n" if search.target.mode=="exec" else b"\n")
    intervals={}
    for leaf in leaves:
        start=at+len(code)
        code.extend(leaf.statement((steps or {}).get(leaf,"")).encode())
        intervals[leaf]=(start,at+len(code))
        code.extend(b"\n")
    if search.target.mode=="exec":
        code.extend(b"}\n")
    return (search.raw[:at]+code+search.raw[at:]).decode(),intervals


def run(search,verdict,check,request,rec):
    sites=exit_sites(search,verdict)
    if not sites:
        return False
    at,leaves=max(sites,key=lambda item:len(item[1]))
    trace=rec["decomposition"]=dict(initial_leaves=len(leaves),probes=[])
    for depth in range(2):
        source,offsets=render(search,at,leaves)
        feedback={}
        if check(source,["program","split_postcondition",str(depth)],feedback):
            rec["stage"]="program"
            return True
        # Only proof failures establish an unresolved logical subgoal; omit parser/type diagnostics.
        issues=[i for i in feedback.get("issues",[]) if "assertion failed" in i["message"]]
        spans=list(diagnostic_subsets.diagnostic_spans(issues))
        missing=[v for v,(lo,hi) in offsets.items() if any(lo<=x<hi or lo<y<=hi for x,y in spans)]
        trace["probes"].append(dict(sent=len(leaves),open=len(missing)))
        if not missing:
            return False
        if depth==0:
            expanded=[c for v in leaves for c in ((children(search,v) or [v]) if v in missing else [v])]
            if expanded!=leaves and len(expanded)<=12:
                leaves=list(dict.fromkeys(expanded))
                continue
        break
    leaf=missing[0]
    givens=[v for k,v in leaf.context if k=="if"]
    entry=sorted((obs.compact(n) for n in a.j.clauses(search.target,"requires") if len(n.text)<=360),
                 key=lambda f:-obs.overlaps(f,leaf.claim))
    facts=[*givens,*entry[:2]]
    options=rules.options(search,SimpleNamespace(actual=leaf.claim),facts)
    calls=[r.call for r in options if r.call]
    if calls and check(render(search,at,leaves,{leaf:calls[0]})[0],["program","leaf_lemma"]):
        rec["stage"]="program"
        return True
    card=dict(goal=leaf.claim,binders=[v for k,v in leaf.context if k=="forall"],
              given=givens[:3],entry=entry[:2])
    if options:
        rule=options[0]
        card["lemma"]=dict(signature=rule.signature,requires=rule.premises,ensures=rule.conclusion)
    prompt=('Supply a local derivation for the one displayed goal. The program introduces the binder, '
            'establishes the conditions and checks the surrounding function. Return {"step":"..."} '
            'with at most two local Verus proof statements.\n'+json.dumps(card,ensure_ascii=False))
    reply=request(prompt,"leaf_step",90)
    try:
        data=json.loads(reply.strip().removeprefix(chr(96)*3+"json").removesuffix(chr(96)*3).strip())
    except ValueError:
        return True
    step=data.get("step") if isinstance(data,dict) else None
    if isinstance(step,str) and 0<len(step)<=550 and step.count(";")<=2 and a.logic.clean_stmts(step):
        for retained in (leaves,[leaf]):
            source,_=render(search,at,retained,{leaf:step})
            if check(source,["model","leaf_step"]):
                rec["stage"]="model"
                break
    return True
