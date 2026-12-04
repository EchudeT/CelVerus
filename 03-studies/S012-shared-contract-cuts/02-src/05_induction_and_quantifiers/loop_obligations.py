"""Synthesize a loop variant from guard direction and cursor updates; expose one residual formula."""
from dataclasses import dataclass
import json
import re

import anchored_proof_edits as syntax
import phase_relations as phase

LOOPS = {"while_expression", "loop_expression", "for_expression"}


def loops(target):
    body = syntax.arg(target.node,"body")
    return [n for n in syntax.walk(body) if n.type in LOOPS] if body is not None else []


def own_nodes(node):
    yield node
    for child in node.named_children:
        if child.type not in LOOPS | {"closure_expression", "function_item"}:
            yield from own_nodes(child)


def loop_clauses(loop, kind):
    block = syntax.arg(loop,"body")
    return [n for n in own_nodes(loop) if n.end_byte <= block.start_byte and n.type == kind+"_clause"]


def direction(name, op, right):
    if op == "=" and right.type == "binary_expression":
        left, op, right = phase.binary(right)
        if syntax.txt(left) != name:
            return None
    elif op in ("+=", "-="):
        op = op[0]
    else:
        return None
    if not re.fullmatch(r"[1-9][0-9_]*(?:u(?:size|8|16|32|64|128)|i(?:size|8|16|32|64|128))?", syntax.txt(right)):
        return None
    return {"+":"up","-":"down"}.get(op)


@dataclass
class Header:
    loop: object
    guard: str
    updates: tuple
    measure: str
    bound: str
    existing_measure: bool


def analyze(search, diagnostics, *, selected=None):
    choices = loops(search.target)
    if not choices:
        return None
    lines = {n for _, group in diagnostics for n in group}
    loop = selected if selected is not None else min(choices,key=lambda n:(
        not any(n.start_point[0]+1<=i<=n.end_point[0]+1 for i in lines), n.end_byte-n.start_byte))
    block = syntax.arg(loop,"body")
    guard = phase.unwrap(syntax.arg(loop,"condition"))
    if block is None:
        return None
    writes = []
    for n in own_nodes(block):
        if n.type in ("assignment_expression","compound_assignment_expr") and (change := phase.write(n)):
            writes.append((n,change))
    measure = bound = ""
    if guard is not None and guard.type == "binary_expression":
        left, op, right = phase.binary(guard)
        reverse = {"<":">", "<=":">=", ">":"<", ">=":"<=", "!=":"!="}
        for variable,cmp,other in ((left,op,right),(right,reverse.get(op),left)):
            if variable.type != "identifier" or cmp not in reverse:
                continue
            name, limit = syntax.txt(variable), syntax.txt(other)
            changes = [direction(name,o,v) for _,(k,o,v) in writes if k==name]
            if any(k in syntax.logic.words(limit) for _,(k,_,_) in writes):
                continue
            if changes and all(x=="up" for x in changes) and cmp in ("<","<=","!="):
                measure, bound = f"({limit}) as int - {name} as int", f"{name} <= ({limit})"
            if changes and all(x=="down" for x in changes) and cmp in (">",">=","!="):
                measure, bound = f"{name} as int - ({limit}) as int", f"({limit}) <= {name}"
            if measure:
                break
    return Header(loop,syntax.txt(guard),tuple(syntax.txt(n) for n,_ in writes),measure,bound,
                  bool(loop_clauses(loop,"decreases")))


def materialize(search, header, measure="", formulas=()):
    # The caller supplies only single Verus expressions. New clauses are inserted
    # before the existing body, preserving executable statements and specifications.
    terms = [x for x in [measure,*formulas] if x]
    if not terms or any(len(x)>700 or not syntax.logic.expression(x) or
        re.search(r"\b(?:requires|ensures|decreases|invariant|proof_from_false|uninterp|axiom|fn)\b|#\s*!?\[\s*(?:verifier|cfg)",x)
        for x in terms):
        return None
    loop = header.loop
    block = syntax.arg(loop,"body")
    decreases = loop_clauses(loop,"decreases")
    inv = loop_clauses(loop,"invariant")
    patches = {}
    if formulas:
        if inv:
            mark = inv[0].children[0].end_byte
            patches[mark] = "\n" + ",\n".join(formulas) + ",\n"
        else:
            mark = decreases[0].start_byte if decreases else block.start_byte
            patches[mark] = "\ninvariant\n" + ",\n".join(formulas) + ",\n"
    if measure and not decreases:
        pos = block.start_byte
        patches[pos] = patches.get(pos,"") + "\ndecreases " + measure + "\n"
    source = search.raw
    for pos,text in sorted(patches.items(),reverse=True):
        source=source[:pos]+text.encode()+source[pos:]
    return source.decode()


def proposals(search, h):
    measure = "" if h.existing_measure else h.measure
    if measure:
        yield measure, ()
    if h.bound:
        yield measure, (h.bound,)


def ask(search, h, kind, residual):
    block = syntax.arg(h.loop,"body")
    # Include one actual failing subexpression plus nearby source; avoid the whole loop or file.
    raw_lines = search.original.splitlines()
    locs = [n for _,g in residual for n in g if block.start_point[0]+1 <= n <= block.end_point[0]+1]
    facts = [syntax.txt(n) for n in syntax.j.clauses(search.target,"requires") if len(n.text)<=280]
    posts = [syntax.txt(n) for n in syntax.j.clauses(search.target,"ensures") if len(n.text)<=300]
    nearby = [raw_lines[n-1].strip() for n in dict.fromkeys(locs) if len(raw_lines[n-1].strip())<=220][:2]
    words = syntax.logic.words(h.guard+" "+" ".join([*h.updates,*nearby]))
    rank = lambda x: -len(words & syntax.logic.words(x))
    card = dict(guard=h.guard or h.loop.type, updates=[x for x in h.updates if len(x)<=180][:4],
                variables=syntax.lexical_env(h.loop,h.loop.start_byte,syntax.bound_params(search.target.params)),
                assumptions=sorted(facts,key=rank)[:2], required=sorted(posts,key=rank)[:1],
                diagnostic=residual[0][0] if residual else "", source=nearby)
    if len(json.dumps(card)) > 2800:
        return None
    return ("Return JSON {\"formula\":\"...\"}. Give exactly one Verus expression for the loop "+kind+
            ". It must hold in the supplied context. No other edits or proof statements.\n"+json.dumps(card))
