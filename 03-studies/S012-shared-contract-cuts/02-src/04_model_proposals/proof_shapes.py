"""Delexicalized Verus statement forests. No symbol from a training proof survives projection."""
from collections import Counter
from math import ceil

import local_rule_space as local

p=local.p
ATOMS={"assert_expression":"assert","call_expression":"call","assert_by_expression":"solver"}


def project(block):
    """Return a forest. Unknown syntax stays explicit and cannot match a known production."""
    out=[]
    for raw in local.children(block):
        n=raw
        while n.type in ("declaration_with_attrs","expression_statement") and len(local.children(n))==1:
            n=local.children(n)[0]
        if n.type in local.IGNORED or (n.type=="declaration_with_attrs" and not local.children(n)):
            continue
        child=local.children(n)
        op=ATOMS.get(n.type)
        if op:
            out.append((op,))
        elif n.type=="let_declaration" and p.arg(n,"pattern") is not None and p.arg(n,"pattern").type=="identifier" and p.arg(n,"value") is not None:
            out.append(("let",))
        elif n.type in ("assert_forall_expression","assert_by_block_expression") and child[-1].type=="block":
            out.append(("forall" if n.type=="assert_forall_expression" else "by",project(child[-1])))
        elif n.type=="if_expression" and (yes:=p.arg(n,"consequence")) is not None:
            other=p.arg(n,"alternative")
            if other is None:
                out.append(("if",project(yes)))
            elif len(local.children(other))==1 and local.children(other)[0].type=="block":
                out.append(("ifelse",project(yes),project(local.children(other)[0])))
            else:
                out.append(("?",))
        else:
            out.append(("?",))
    return tuple(out)


def size(forest):
    return sum(1+sum(size(block) for block in node[1:]) for node in forest)


def supported(forest):
    return all(n[0]!="?" and all(supported(b) for b in n[1:]) for n in forest)


def fragments(forest):
    """Whole balanced subforests or adjacent sibling subsequences; never erase a compound body."""
    for j in range(len(forest)):
        for k in range(j+1,len(forest)+1):
            seq=forest[j:k]
            if not supported(seq):
                break
            yield seq
        for child in forest[j][1:]:
            yield from fragments(child)


def show(forest):
    return ";".join(n[0]+"".join("{"+show(b)+"}" for b in n[1:]) for n in forest)


def seg_cost(forest,library):
    """Minimum number of complete learned chunks whose concatenation equals this body."""
    dp=[0]+[float("inf")]*len(forest)
    for j in range(len(forest)):
        if dp[j]!=float("inf"):
            for end in range(j+1,len(forest)+1):
                if forest[j:end] in library:
                    dp[end]=min(dp[end],dp[j]+1)
    return dp[-1]


def library(rows):
    lengths=sorted(size(r["shape"]) for r in rows if supported(r["shape"]) and r["shape"])
    bound=lengths[ceil(.9*len(lengths))-1] if lengths else 0
    freq=Counter()
    projects={}
    for r in rows:
        for f in set(fragments(r["shape"])):
            if size(f)<=bound:
                freq[f]+=1
                projects.setdefault(f,set()).add(r["family"])
    return bound, {f:(len(v),freq[f]) for f,v in projects.items() if len(v)>=2}
