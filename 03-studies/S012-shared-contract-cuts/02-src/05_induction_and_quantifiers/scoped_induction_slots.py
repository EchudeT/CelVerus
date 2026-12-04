"""Join model slot revisions, lift their private proof declarations, and preserve local scope."""
from itertools import islice, product, zip_longest
import re

import induction_residuals as local

rank,p=local.rank,local.p
PREFIX=b"verus! { proof fn caller_scope() {\n"


def lifted(plan, target):
    src=PREFIX+plan.body.encode()+b"\n} }"
    tree=rank.contracts.lexical.tree(src)
    funcs=[n for n in p.rep.walk(tree) if n.type=="function_item"]
    if not funcs:
        return
    if len(funcs)==1:
        yield plan
        return
    if len(funcs)!=2:
        return
    child=funcs[1]
    if not re.match(rb"(?:pub\s+)?proof\s+fn\b",child.text):
        return
    # Only a checked sibling declaration may escape the local proof slot.
    lo,hi=child.start_byte-len(PREFIX),child.end_byte-len(PREFIX)
    raw=plan.body.encode()
    body=(raw[:lo]+raw[hi:]).decode()
    decl=child.text.decode()
    names=rank.contracts.symbols(target.node.text.decode())
    unfolds=[]
    for n in p.rep.walk(child):
        if n.type!="call_expression" or n.parent.type!="expression_statement":
            continue
        fn,args=p.call(n)
        if fn not in ("reveal","reveal_with_fuel") or not args:
            continue
        terminal=args[0].text.decode().split("::")[-1]
        if terminal in names:
            unfolds.append(n.parent.text.decode())
    for extra in dict.fromkeys(["","\n".join(dict.fromkeys(unfolds))]):
        yield rank.contracts.Plan(extra+"\n"+body,plan.measure,decl)


def type_arguments(plan,target):
    yield plan
    types=list(target.generics)
    if not types or not all(re.fullmatch(r"[a-zA-Z_]\w*",t) for t in types):
        return
    concrete=target.name+"::<"+", ".join(types)+">"
    head=re.compile(r"\b"+re.escape(target.name)+r"(?=\s*\()")
    body=head.sub(concrete,plan.body)
    if body!=plan.body:
        yield rank.contracts.Plan(body,plan.measure,plan.helper)


def slot_combinations(initial, repair):
    keys=list(dict.fromkeys([*initial,*repair]))
    options=[]
    for k in keys:
        a,b=initial.get(k,""),repair.get(k,initial.get(k,""))
        variants=[a,b]
        if a and b and a!=b:
            variants.extend(["{\n"+b+"\n}\n"+a,"{\n"+a+"\n}\n"+b])
        options.append(list(dict.fromkeys(variants)))
    yield from (dict(zip(keys,values)) for values in product(*options))


def plans(target,shape,decision,repair):
    def variants(slots):
        for raw in local.candidates(target,shape,slots):
            for plan in lifted(raw,target):
                yield from type_arguments(plan,target)
    streams=[variants(slots) for slots in islice(slot_combinations(decision,repair),16)]
    seen=set()
    for line in zip_longest(*streams):
        for plan in line:
            if plan and plan not in seen:
                seen.add(plan)
                yield plan
