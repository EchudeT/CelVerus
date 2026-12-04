"""Ground visible lemma calls and measure their marginal postcondition coverage."""
from itertools import islice, product
import re

from repository_derivation import join

j = join.j


def features(nodes):
    return {name for node in nodes for name in
            re.findall(r"\b([A-Za-z_]\w*)\s*(?:::<[^;\n()]*>)?\s*\(", j.fs.text(node))}


def programs(repo, target, checks):
    cat = repo.catalog
    goals = join.atoms(j.clauses(target,"ensures"))
    heads = features(goals)
    facts = {j.normalized(j.fs.text(n)) for n in join.atoms(j.clauses(target,"requires"))}
    wanted = {j.normalized(j.fs.text(n)) for n in goals}
    ranked = {}
    for d in cat.rules:
        if d.library or d is target or d.result or "self" in d.params:
            continue
        name = cat.call_owner(d,target)
        if not name:
            continue
        posts = join.atoms(j.clauses(d,"ensures"))
        shared = features(posts) & heads
        if not shared:
            continue
        params = list(d.params)
        domains = [sorted((x for x,ty in target.params.items() if ty==d.params[k]),
                          key=lambda x:(x!=k,x)) for k in params]
        if d.generics:
            if not d.generics.keys() <= target.generics.keys():
                continue
            name += "::<"+", ".join(d.generics)+">"
        pres = join.atoms(j.clauses(d,"requires"))
        for values in islice(product(*domains),12):
            env = dict(zip(params,values))
            def keys(nodes):
                return {j.normalized(j.fs.replace(n,env)) for n in nodes}
            try:
                matches = len(keys(posts) & wanted)
                needed = len(keys(pres) - facts)
            except ValueError:
                continue
            call = name+"("+", ".join(values)+");"
            rank = (-matches,-len(shared),needed,-sum(k==v for k,v in env.items()),
                    d.module!=target.module,len(call),call)
            ranked[call] = rank
    calls = sorted(ranked,key=ranked.get)[:2]
    candidates = [(c,) for c in calls]
    if len(calls)==2:
        candidates.append(tuple(calls))
    # An existing, type-checked sketch provides a second source of chains.
    for c in checks:
        if not c["errors"] or not all(e.partition(" | ")[0] in
            ("assertion failed","postcondition not satisfied","precondition not satisfied") for e in c["errors"]):
            continue
        inner = c["body"].strip()[1:-1].splitlines()
        chain = tuple(l.strip() for l in inner if l.strip() and not l.strip().startswith("assert("))
        if chain and all(re.fullmatch(r"[\w:(][^{};]*\);",l) for l in chain):
            candidates.append(chain)
            break
    return list(dict.fromkeys([(),*candidates]))


def probe(plan, verify, original, max_checks=6):
    """Only an error-free verification certifies the surviving (chain, clause) pairs."""
    goals, chains = plan["goals"], plan["chains"]
    live = {(i,k) for i in range(len(chains)) for k in range(len(goals))}
    empty_failed = set()
    log = []
    for _ in range(max_checks):
        if not live:
            break
        parts = [b"{\n"]
        line = original[:plan["body_start"]].count(b"\n")+1
        # Preserve the header line count after replacing ensures.
        sites = {}
        def emit(s,site):
            nonlocal line
            code = (s+"\n").encode()
            for n in range(line+1,line+1+code.count(b"\n")):
                sites[n] = site
            parts.append(code)
            line += code.count(b"\n")
        for i,chain in enumerate(chains):
            active = sorted(k for h,k in live if h==i)
            if not active:
                continue
            emit("assert(true) by {",(i,None))
            for call in chain:
                emit(call,(i,None))
            for k in active:
                emit("assert(true) by { assert("+ goals[k] +"); };",(i,k))
            emit("};",(i,None))
        parts.append(b"}")
        lo,hi = plan["ensures"]
        stub = b"ensures true, "+b"\n"*original[lo:hi].count(b"\n")
        source = (original[:lo]+stub+original[hi:plan["body_start"]]+b"".join(parts)
                  +original[plan["body_end"]:])
        outcome = verify(source)
        log.append(dict(seconds=outcome["seconds"], summary=outcome["summary"],
                        errors=[e["message"] for e in outcome["errors"]]))
        if outcome["verified"]:
            return sorted(live),sorted(empty_failed),log
        drop = set()
        for error in outcome["errors"]:
            for file,n,*_ in error["spans"]:
                if file.replace("\\","/")!=plan["file"] or n not in sites:
                    continue
                i,k = sites[n]
                if k is None:
                    drop.update(x for x in live if x[0]==i)
                else:
                    drop.add((i,k))
                    if i==0 and error["message"]=="assertion failed":
                        empty_failed.add(k)
        if not drop:
            break
        live -= drop
    return [],sorted(empty_failed),log
