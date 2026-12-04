"""Resolve unqualified proof symbols introduced by a model after the initial evidence slice."""
from dataclasses import replace
from itertools import islice, product

import invented_lemmas as local

p, patch, sections, words = local.p, local.patch, local.sections, local.words
Plan = local.Plan


def sites(cat, target):
    result=local.sites(cat,target)
    visible=local.previous.factor.j.visible_transport.Catalog(cat)
    paths={}
    for d in cat.rules:
        if d is target or d.kind or not d.public and d.library:
            continue
        path=visible.call_owner(d,target)
        if path and "::" in path:
            paths.setdefault(d.name,set()).add(path)
    for site in result:
        site.proof_paths=paths
    return result


def card(site):
    msg,menu=local.card(site)
    return ("You may name a proof function outside the list below. The compiler can resolve an unqualified "
            "free proof call or broadcast use against accessible repository and vstd declarations.\n"+msg,menu)


def references(body):
    prefix=b"verus! { proof fn bridge_site() {\n"
    root=p.rep.syntax().parse(prefix+body.encode()+b"\n} }").root_node
    refs={}
    declared=set()
    for n in p.rep.walk(root):
        if n.type=="function_item":
            name=p.arg(n,"name")
            if name is not None:
                declared.add(name.text.decode())
        if n.type=="broadcast_use":
            names=[c for c in n.named_children if c.type=="identifier"]
        elif n.type=="call_expression":
            fn=p.arg(n,"function")
            if fn is not None and fn.type=="generic_function":
                fn=p.arg(fn,"function")
            names=[fn] if fn is not None and fn.type=="identifier" else []
        else:
            continue
        for name in names:
            refs.setdefault(name.text.decode(),[]).append((name.start_byte-len(prefix),name.end_byte-len(prefix)))
    return {k:v for k,v in refs.items() if k not in declared}


def rewrite(body,occurrences,binding):
    raw=body.encode()
    edits=[(lo,hi,path) for name,path in binding.items() if path for lo,hi in occurrences.get(name,())]
    for lo,hi,path in sorted(edits,reverse=True):
        raw=raw[:lo]+path.encode()+raw[hi:]
    return raw.decode()


def plans(site,reply):
    basic=local.plans(site,reply)
    out=list(basic)
    for plan in basic:
        refs=references(plan.body)
        alternatives={k:sorted(site.proof_paths[k]) for k in refs
                      if k in site.proof_paths and k not in site.scope}
        if not alternatives:
            continue
        short=references(plan.without_cut)
        # Preserve original bodies first. Try resolving all names, then optional subsets.
        domains=list(alternatives.values())
        variants=islice(product(*[v+[None] for v in domains]),64)
        for values in variants:
            binding=dict(zip(alternatives,values))
            if any(values):
                out.append(replace(plan,body=rewrite(plan.body,refs,binding),
                                   without_cut=rewrite(plan.without_cut,short,binding)))
    return list(dict.fromkeys(out))
