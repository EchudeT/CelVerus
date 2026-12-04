"""Use a lemma wherever its instantiated residual precondition holds in the caller."""
from itertools import islice, product
import re

import anchored_proof_edits as local


def normal(s):
    return re.sub(r"\s+","",s)


def lift(search,d,env,call):
    available = {normal(local.txt(n)) for n in local.j.clauses(search.target,"requires")}
    clauses = [local.logic.fs.replace(n,env) for n in local.j.clauses(d,"requires")]
    guards = [q for q in clauses if normal(q) not in available]
    if guards and len("".join(guards))<=520:
        return "if "+" && ".join("("+g+")" for g in guards)+" { "+call+" }"


def candidates(search,site,decls):
    if site.kind=="value":
        return
    for path,d,_ in decls:
        if d.mode!="proof":
            continue
        domains = [[v for v,t in site.scope.items() if t and t==typ] for typ in d.params.values()]
        for values in islice(product(*domains),3):
            env = dict(zip(d.params,values))
            call = local.j.ct.induction.branch.call_text(d.name if "self" in env else path,d.params,env)
            if result:=lift(search,d,env,call):
                yield result


def from_model(search,proposal,decls):
    raw = proposal.strip().rstrip(";")
    node = local.logic.fs.node(raw)
    if not node or node.type!="call_expression" or ";" in raw:
        return
    fun,args = local.arg(node,"function"),local.arg(node,"arguments")
    if fun is None or args is None:
        return
    method = fun.type=="field_expression"
    actual = ([local.txt(local.arg(fun,"value"))] if method else [])+[local.txt(n) for n in args.named_children]
    name = local.txt(local.arg(fun,"field")) if method else local.txt(fun).split("::")[-1]
    ds = [d for path,d,_ in decls if d.mode=="proof" and d.name==name and len(d.params)==len(actual)]
    if len(ds)==1 and all(len(v)<=360 for v in actual):
        d, = ds
        if result:=lift(search,d,dict(zip(d.params,actual)),raw+";"):
            yield result
