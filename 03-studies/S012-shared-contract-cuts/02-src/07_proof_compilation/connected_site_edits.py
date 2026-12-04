"""Enumerate compatible subsets of local positional edits from one model proposal."""
from copy import copy
from dataclasses import replace
from itertools import combinations, zip_longest
from types import SimpleNamespace
import json
import re

import loop_obligations as loops
import obligation_focus as focus

a=focus.edits


def pieces(answer,task,*,all_invariants=False):
    try:
        obj=json.loads(re.sub(r"^\x60\x60\x60(?:json)?\s*|\s*\x60\x60\x60$","",answer.strip()))
    except ValueError:
        return []
    if not isinstance(obj,dict):
        return []
    result=[]
    inv=obj.get("invariants",[])
    measure=obj.get("measure","")
    if task.header and isinstance(inv,list) and isinstance(measure,str):
        valid=[f for f in (inv if all_invariants else inv[:6]) if isinstance(f,str) and len(f)<=700 and a.logic.expression(f)]
        measure=measure if not task.header.existing_measure and a.logic.expression(measure) else ""
        if valid or measure:
            result.append(("header",(measure,tuple(valid))))
    values=obj.get("sites",{})
    for i,site in enumerate(task.sites):
        v=values.get("S"+str(i)) if isinstance(values,dict) else None
        if isinstance(v,str) and v.strip() and len(v)<=1400:
            result.append((i,v))
    return result


def site_source(search, site, value, persistent_ghost):
    checked=focus.render(search,site,value)
    if checked is None or not persistent_ghost or site.kind!="before" or not value.lstrip().startswith("let ghost "):
        return checked
    # Validate the entire payload through the ordinary proof editor first.
    # Only leading ghost lets may escape the proof block into the surrounding scope.
    wrapped=("verus! { fn site() {\n"+value+"\n} }").encode()
    tree=a.p.rep.syntax().parse(wrapped).root_node
    if tree.has_error:
        return None
    fn=next((n for n in a.walk(tree) if n.type=="function_item"),None)
    body=a.arg(fn,"body") if fn else None
    statements=[n for n in body.named_children if n.type not in a.SKIP] if body else []
    end=None
    for n in statements:
        if n.type=="declaration_with_attrs":
            n=n.named_children[-1]
        if n.type!="let_declaration" or not any(c.type=="ghost" for c in n.children):
            break
        end=n.end_byte
    if end is None:
        return None
    bindings=wrapped[body.start_byte+1:end]
    rest=wrapped[end:body.end_byte-1].strip()
    insert=bindings + (b"\nproof {\n"+rest+b"\n}" if rest else b"") + b"\n"
    return (search.raw[:site.start]+insert+search.raw[site.end:]).decode()


def render(search,task,subset,*,persistent_ghost=False):
    edits=[]
    header=None
    for k,value in subset:
        if k=="header":
            header=value
            continue
        site=task.sites[k]
        source=site_source(search,site,value,persistent_ghost)
        if source is None:
            return None
        # Each legal single-site renderer preserves both source margins.
        end=len(source.encode())-(len(search.raw)-site.end)
        edits.append((site.start,site.end,source.encode()[site.start:end]))
    raw=search.raw
    last=len(raw)+1
    for lo,hi,value in sorted(edits,reverse=True):
        if hi>last:
            return None
        raw=raw[:lo]+value+raw[hi:]
        last=lo
    if not header:
        return raw.decode()
    view=copy(search)
    h=task.header
    if edits:
        tree=a.p.rep.syntax().parse(raw).root_node
        loc=a.arg(search.target.node,"name").start_byte
        node=tree.descendant_for_byte_range(loc,loc+1)
        while node is not None and node.type!="function_item":
            node=node.parent
        if node is None:
            return None
        before=loops.loops(search.target)
        after=loops.loops(SimpleNamespace(node=node))
        if len(before)!=len(after):
            return None
        h=replace(h,loop=after[before.index(h.loop)])
        view.raw,view.original=raw,raw.decode()
    return loops.materialize(view,h,*header)


def candidates(search,task,reply):
    parts=pieces(reply,task)
    for size in range(len(parts),0,-1):
        for subset in combinations(parts,size):
            src=render(search,task,subset)
            if src is not None:
                yield [str(k) for k,_ in subset],src


def original_sites(search,task,original):
    """Remove only first-stage header guesses; preserve the masked input's own annotations."""
    if original is None or search.raw==original.raw or not task.header:
        return None
    current=task.header.loop
    before=loops.loops(original.target)
    after=loops.loops(search.target)
    if len(before)!=len(after):
        return None
    source=before[after.index(current)]
    body=a.arg(current,"body")
    old_body=a.arg(source,"body")
    if search.raw[:current.start_byte]!=original.raw[:source.start_byte] or search.raw[body.start_byte:]!=original.raw[old_body.start_byte:]:
        return None
    delta=body.start_byte-old_body.start_byte
    anchors=[]
    for site in task.sites:
        if site.end<=current.start_byte:
            anchors.append(site)
        elif site.start>=body.start_byte:
            anchors.append(replace(site,start=site.start-delta,end=site.end-delta))
        else:
            return None
    h=loops.analyze(original,[],selected=source)
    clauses=loops.loop_clauses(current,"decreases")
    terms=[a.txt(n) for c in clauses for n in c.named_children if n.type not in a.SKIP]
    measure=terms[0] if len(terms)==1 and not h.existing_measure else ""
    return replace(task,sites=anchors,header=h),measure


def dependency_candidates(search,task,reply,original=None):
    parts=pieces(reply,task,all_invariants=True)
    if not parts:
        return
    # Alternate joint edits, singleton edits and leave-one-out trials within a small budget.
    yield_order=[tuple(parts)]
    for group in zip_longest(combinations(parts,1),combinations(parts,max(1,len(parts)-1)),combinations(parts,2)):
        yield_order.extend(subset for subset in group if subset)
    seen=set()
    clean=original_sites(search,task,original)
    for subset in yield_order:
        keys=tuple(k for k,_ in subset)
        if keys in seen:
            continue
        seen.add(keys)
        src=render(search,task,subset,persistent_ghost=True)
        if src is not None:
            yield [str(k) for k in keys],src
        if clean:
            base,measure=clean
            subset=list(subset)
            if measure:
                clause=next((i for i,(k,_) in enumerate(subset) if k=="header"),None)
                if clause is None:
                    subset.append(("header",(measure,())))
                elif not subset[clause][1][0]:
                    subset[clause]=("header",(measure,subset[clause][1][1]))
            src=render(original,base,subset,persistent_ghost=True)
            if src is not None:
                yield ["original",*[str(k) for k in keys]],src
