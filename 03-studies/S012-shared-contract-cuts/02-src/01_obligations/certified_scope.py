"""Check the equivalence of an unfolded local obligation and its caller postcondition before generation."""
from copy import copy
import time

import contract_sketch as sketch
import open_cut_trial as kernel

p, Plan, patch, words, sections = sketch.p, sketch.Plan, sketch.patch, sketch.words, sketch.sections
plans = sketch.plans
native = sketch.native


def braced(expr):
    return "{\n"+expr+"\n}"


def binders(bind):
    return ", ".join(k+(": "+v if v else "") for k,v in bind.items())


def close(ops,leaf,statements=None):
    expr = leaf
    for kind, arg in reversed(ops):
        if kind=="if":
            if statements is not None:
                statements="if "+braced(arg)+" {\n"+statements+"\n}"
            expr = "("+braced(arg)+") ==> ("+braced(expr)+")"
        else:
            head = "forall |"+binders(arg)+"| "
            if statements is not None:
                statements="assert "+head+braced(expr)+" by {\n"+statements+"\n}"
            expr = head+braced(expr)
    return expr if statements is None else statements


def projection(site, ops, leaf, target, pre):
    new = copy(site)
    new.operations = ops
    new.scope = dict(target.params)
    new.givens = list(pre)
    for kind,arg in ops:
        if kind=="if":
            new.givens.append(arg)
        else:
            new.scope.update(arg)
    new.leaf = leaf
    new.wrap = lambda statements:close(ops,leaf,statements)
    return new


def ladder(cat,target,site,pre):
    focus = native.fs.Focus(cat,target)
    focus.used.update(words(" ".join([site.post,*pre])))
    node = focus.shape(site.post)
    ops, levels = [], []
    while node["kind"] in ("forall","implies"):
        ops.append(("forall",node["bind"]) if node["kind"]=="forall" else ("if",node["guard"]))
        node=node["child"]
        levels.append((list(ops),node["expr"]))
    for operations,leaf in reversed(levels):
        yield projection(site,operations,leaf,target,pre),"typed"
        if any(k=="forall" and any(v.values()) for k,v in operations):
            inferred=[(k,dict.fromkeys(v,"") if k=="forall" else v) for k,v in operations]
            yield projection(site,inferred,leaf,target,pre),"inferred"


def equivalence_source(raw,target,site):
    region=p.arg(target.node,"body")
    clause=next(n for n in p.rep.walk(target.node) if n.type=="ensures_clause")
    original, closed = braced(site.post),braced(close(site.operations,site.leaf))
    eq="ensures ("+original+") <==> ("+closed+"),\n"
    proof=site.wrap("assert("+braced(site.leaf)+");")
    body="{\nif "+original+" {\n"+proof+"\nassert("+closed+");\n}\nif "+closed+" {\n"+proof+"\nassert("+original+");\n}\n}"
    return (raw[:clause.start_byte]+eq.encode()+raw[clause.end_byte:region.start_byte]+
            body.encode()+raw[region.end_byte:]).decode()


def prepare(cat,target):
    started=time.monotonic()
    raw=cat.modules[target.file]
    options=sketch.sites(cat,target)
    visible=native.factor.j.visible_transport.Catalog(cat)
    pre=[n.text.decode() for n in native.factor.j.clauses(target,"requires")]
    result, receipts=[],[]
    for i,site in enumerate(options):
        selected=projection(site,[],site.post,target,pre)
        audits=[]
        limit=started+28*(i+1)/len(options)
        for proposal,mode in ladder(visible,target,site,pre):
            left=limit-time.monotonic()
            if left<=1 or len(audits)>=8:
                break
            probe=equivalence_source(raw,target,proposal)
            # This scratch theorem has the original requires and the equivalence
            # as its sole postcondition. Deliveries always use the untouched source.
            v=kernel.verify(probe,probe,min(5,left))
            audits.append(dict(depth=len(proposal.operations),mode=mode,theorem=kernel.base.digest(probe),
                               verified=v["verifier_accepted"],timeout=v["timeout"]))
            if v["verifier_accepted"]:
                selected=proposal
                break
        result.append(selected)
        receipts.append(dict(post=site.post,old_depth=len(site.operations),selected_depth=len(selected.operations),
                             leaf=selected.leaf,probes=audits))
    return result,receipts


def card(site):
    message,menu=sketch.card(site)
    if not site.operations:
        # The lexical context is exactly the caller; avoid implying two different obligations.
        message=message.replace("\nOriginal: "+site.post+"\n","\n",1)
    return message,menu
