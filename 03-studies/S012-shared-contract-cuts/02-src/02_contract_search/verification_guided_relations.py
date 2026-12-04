"""Extend a model candidate at verifier-reported assertions using locally instantiated proof contracts."""
from types import SimpleNamespace
import re

import call_premise_rules as rules
import shared_relation_search as base

a,j=base.a,base.j


def active_facts(view,node):
    facts=list(base.interface(view,"requires"))
    child=node
    while child.parent:
        parent=child.parent
        if parent.type=="if_expression":
            cond=a.arg(parent,"condition")
            if cond is not None:
                if child==a.arg(parent,"consequence"):
                    facts.append(a.txt(cond))
                elif child==a.arg(parent,"alternative"):
                    facts.append("!("+a.txt(cond)+")")
        if parent.type=="block":
            for prev in parent.named_children:
                if prev.end_byte>child.start_byte:
                    break
                if prev.type=="expression_statement" and prev.named_children:
                    prev=prev.named_children[0]
                if prev.type in ("assert_expression","assert_by_block_expression") and prev.named_children:
                    facts.append(a.txt(prev.named_children[0]))
        if parent.type=="function_item":
            break
        child=parent
    return list(dict.fromkeys(facts))


def proposals(view,source,issues):
    raw=source.encode()
    start=view.target.node.start_byte
    end=len(raw)-(len(view.raw)-view.target.node.end_byte)
    # Parse only the target fragment. Native byte offsets still refer to the unmodified full Rust file.
    lead=b"verus! { "
    tree=a.p.rep.syntax().parse(lead+raw[start:end]+b" }").root_node
    offset=start-len(lead)
    found=set()
    for issue in issues:
        if "assertion failed" not in issue["message"]:
            continue
        spans=sorted(issue["spans"],key=lambda z:not z.get("is_primary"))
        for sp in spans:
            if not sp["file_name"].replace("\\","/").endswith("candidate.rs"):
                continue
            lo,hi=sp["byte_start"],sp["byte_end"]
            if not start<=lo<hi<=end:
                continue
            node=tree.descendant_for_byte_range(lo-offset,hi-offset)
            while node and node.type not in ("assert_expression","assert_by_block_expression","assert_forall_expression"):
                node=node.parent
            if not node or node.start_byte in found:
                continue
            found.add(node.start_byte)
            facts=active_facts(view,node)
            if node.type=="assert_forall_expression":
                closure=node.named_children[0]
                if closure.type!="closure_expression":
                    continue
                body=a.arg(closure,"body")
                if any(n.type=="implies" for n in node.children):
                    facts.append(a.txt(body))
                    goal=node.named_children[-2]
                else:
                    goal=body
            else:
                goal=node.named_children[0]
            if goal is None:
                continue
            claim=a.txt(goal)
            variants=[opt.call for opt in rules.options(view,SimpleNamespace(actual=claim),facts) if opt.call]
            symbols=base.words(claim)
            for symbol in sorted(symbols):
                ds=[d for d in view.cat.byname.get(symbol,()) if d.mode=="spec" and not d.library
                    and view.cat.call_owner(d,view.target)]
                if len(ds)==1:
                    d=ds[0]
                    block=a.arg(d.node,"body")
                    if block is not None and (d.module==view.target.module or b"open" in d.node.text[:block.start_byte-d.node.start_byte].split()):
                        path=view.cat.call_owner(d,view.target)
                        if path.startswith("Self::"):
                            path=view.target.owner+path[4:]
                        variants.append("reveal("+path+");")
            if re.search(r"(?<![&])[&](?![&])|<<|>>|\^",claim):
                variants.append("assert("+claim+") by(bit_vector);")
            if re.search(r"\s[*%/]\s",claim):
                variants.append("assert("+claim+") by(nonlinear_arith);")
            for step in dict.fromkeys(variants):
                if step.encode() in node.text:
                    continue
                if node.type=="assert_expression":
                    at=node.end_byte+offset
                    insertion=" by {\n"+step+"\n}"
                else:
                    block=node.named_children[-1]
                    if block.type!="block":
                        continue
                    at=block.start_byte+offset+1
                    insertion="\n"+step+"\n"
                yield (raw[:at]+insertion.encode()+raw[at:]).decode()
            break
