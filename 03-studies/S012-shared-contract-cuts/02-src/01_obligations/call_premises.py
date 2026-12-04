"""Map a native precondition span and its labelled declaration to one caller expression."""
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
import re

import loop_call_preconditions as pre
import proof_dependencies as deps

a = pre.a
arg, txt = pre.arg, pre.txt


@dataclass
class Demand:
    call: object
    actual: str
    formal: str
    statement: object
    loop: object

    @property
    def key(self):
        return (" ".join(txt(self.call).split()), self.actual)


def at_entry(search, call, declaration):
    name, params, clause, _ = declaration
    if call.type == "index_expression":
        values = [n for n in call.named_children if n.type not in a.SKIP]
    else:
        used, values = pre.call_parts(call)
        if used != name:
            return None
    if len(params) != len(values):
        return None
    scope = a.lexical_env(call,call.start_byte,a.bound_params(search.target.params))
    env = {}
    for formal,node in zip(params,values):
        wrapped = re.fullmatch(r"(Tracked|Ghost)\((\w+)\)",formal)
        if wrapped:
            constructor, inner = pre.call_parts(node) if node.type=="call_expression" else ("",[])
            if constructor==wrapped[1] and len(inner)==1:
                node = inner[0]
            else:
                env[wrapped[2]] = "("+pre.spec_value(node,search,scope,{})+"@)"
                continue
            formal = wrapped[2]
        if not pre.IDENT.fullmatch(formal):
            return None
        if node.type=="reference_expression" and (value:=arg(node,"value")) is not None:
            node = value
        env[formal] = pre.spec_value(node,search,scope,{})
    # At the pre-call insertion point old(parameter) denotes the current actual.
    # The caller's own entry assumptions are kept verbatim and separately labelled.
    formal_text = re.sub(r"\bold\(\s*(\w+)\s*\)",lambda m:m[1] if m[1] in env else m[0],txt(clause))
    if re.search(r"\bold\s*\(",formal_text):
        return None
    return pre.substitute(formal_text,env)


@lru_cache(maxsize=32)
def macro_body(file, start, end):
    raw = file.read_bytes()
    # Parse the contents as top-level Verus, retaining source row and byte columns.
    prefix = re.sub(rb"[^\r\n]",b" ",raw[:start+1])
    return a.p.rep.syntax().parse(prefix+raw[start+1:end-1]).root_node


def declaration(search, span):
    decl = pre.declared_clause(search,span)
    path = Path(span["file_name"]).resolve()
    if decl or not path.is_relative_to(search.cat.vstd.resolve()) or not path.is_file():
        return decl
    tree = pre.library_tree(str(path))
    point = (span["line_start"]-1,span["column_start"]-1)
    leaf = tree.descendant_for_point_range(point,point)
    aliases = set(re.findall(rb"\buse\s+verus\s+as\s+(\w+)\s*;",tree.text))
    for n in deps.enclosing(leaf):
        if n.type=="token_tree" and n.parent.type=="macro_invocation" and n.parent.children[0].text in aliases:
            root = macro_body(path,n.start_byte,n.end_byte)
            return pre.declared_clause(search,span,root=root)
    return None


def resolve(search, verdict):
    body = arg(search.target.node,"body")
    if body is None:
        return []
    result = {}
    for issue in verdict["issues"]:
        if issue["message"]!="precondition not satisfied":
            continue
        primary = next((p for p in issue["spans"] if p["is_primary"] and Path(p["file_name"]).name=="candidate.rs"),None)
        if not primary:
            continue
        lo,hi = primary["byte_start"],primary["byte_end"]
        if not body.start_byte<=lo<hi<=body.end_byte:
            continue
        leaf = body.descendant_for_byte_range(lo,hi)
        call = next((n for n in deps.enclosing(leaf) if n.start_byte==lo and n.end_byte==hi and
                     n.type in ("call_expression","index_expression")),None)
        if call is None:
            continue
        ancestors = list(deps.enclosing(call))
        stmt = next((n for n in ancestors if n.parent and n.parent.type=="block"),None)
        loop = next((n for n in ancestors if n.type in pre.loops.LOOPS),None)
        if stmt is None:
            continue
        for span in issue["spans"]:
            if span.get("label")!="failed precondition":
                continue
            d = declaration(search,span)
            if d is None:
                continue
            try:
                actual = at_entry(search,call,d)
            except ValueError:
                continue
            if actual and len(actual)<=700:
                result[(lo,actual)] = Demand(call,actual,txt(d[2]),stmt,loop)
    return sorted(result.values(),key=lambda need:need.call.start_byte)


def control_facts(node):
    """Branch predicates and the predicates of earlier paths that necessarily returned."""
    facts = list(deps.guards(node))
    for ancestor in deps.enclosing(node):
        block = ancestor.parent
        if block is None or block.type=="function_item":
            break
        if block.type!="block":
            continue
        for child in block.named_children:
            if child.end_byte>ancestor.start_byte:
                break
            earlier = pre.unwrap_stmt(child)
            if earlier.type!="if_expression" or arg(earlier,"alternative") is not None:
                continue
            then = arg(earlier,"consequence")
            statements = [pre.unwrap_stmt(c) for c in then.named_children if c.type not in a.SKIP] if then else []
            if statements and statements[-1].type=="return_expression":
                facts.append("!("+txt(arg(earlier,"condition"))+")")
    return list(dict.fromkeys(facts))
