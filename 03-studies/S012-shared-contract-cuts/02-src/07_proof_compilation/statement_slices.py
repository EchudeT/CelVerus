"""Compile an assertion and the local let bindings it reads as one proof alternative."""
import re

import diagnostic_subsets as subsets

edits = subsets.edits
a = edits.a


def statements(payload):
    enclosed = ("{\n"+payload+"\n}").encode()
    root = a.p.rep.syntax().parse(b"verus! { proof fn fragment() "+enclosed+b" }").root_node
    fn = next((n for n in a.walk(root) if n.type=="function_item"), None)
    block = a.arg(fn,"body") if fn else None
    if root.has_error or block is None or block.text != enclosed:
        return []
    nodes = [n for n in block.named_children if n.type not in a.SKIP]
    if len(nodes)==1:
        expr = unwrap(nodes[0])
        if expr.type=="proof_block":
            block = next((n for n in expr.named_children if n.type=="block"),None)
            return [n for n in block.named_children if n.type not in a.SKIP] if block else []
    return nodes


def unwrap(stmt):
    while stmt.type in ("declaration_with_attrs","expression_statement") and stmt.named_children:
        stmt = stmt.named_children[-1] if stmt.type=="declaration_with_attrs" else stmt.named_children[0]
    return stmt


def slices(payload):
    nodes = statements(payload)
    for i,stmt in enumerate(nodes):
        claim = unwrap(stmt)
        if not claim.type.startswith("assert"):
            continue
        used = a.logic.words(a.txt(claim))
        bindings = []
        for earlier in reversed(nodes[:i]):
            let = unwrap(earlier)
            if let.type!="let_declaration":
                continue
            name = a.txt(a.arg(let,"pattern"))
            if name.isidentifier() and name in used:
                bindings.append(a.txt(earlier))
                used.remove(name)
                used.update(a.logic.words(a.txt(a.arg(let,"value"))))
        yield "\n".join([*reversed(bindings),a.txt(stmt)])


def compile_slice(view,site,payload):
    existing = edits.site_source(view,site,payload,False)
    if existing is not None:
        return existing
    # An assertion-by can have its own requires clause. Validate its AST owner
    # before admitting this syntax inside an existing proof-only insertion.
    if site.kind not in ("before","proof","forall") or site.start!=site.end:
        return None
    if a.logic.TRUST.search(payload) or re.search(
        r"\b(?:proof_from_false|uninterp|axiom|fn|ensures|decreases_when)\b|#\s*!?\[\s*(?:cfg|verifier)",payload):
        return None
    nodes = statements(payload)
    if not nodes:
        return None
    claim = unwrap(nodes[-1])
    if claim.type!="assert_by_expression" or any(unwrap(n).type!="let_declaration" for n in nodes[:-1]):
        return None
    owned = [c for c in claim.named_children if c.type=="requires_clause"]
    count = sum(n.type=="requires_clause" for stmt in nodes for n in a.walk(stmt))
    if not owned or count!=len(owned):
        return None
    wrapped = payload if site.kind=="proof" else (site.head if site.kind=="forall" else "proof {")+"\n"+payload+"\n}"
    return (view.raw[:site.start]+("\n"+wrapped+"\n").encode()+view.raw[site.end:]).decode()


def try_claims(view,task,reply,probe,active):
    pool = subsets.atoms(task,reply)
    joint = subsets.render((view,task,""),pool) if pool else None
    if joint is not None and joint!=view.original and active():
        if (probe(joint,["joint",*[str(i) for i in range(len(pool))]]) or {}).get("accepted"):
            return True
    generated = set()
    for atom in pool:
        if atom.kind!="site" or task.sites[atom.site].kind=="value":
            continue
        for payload in slices(atom.text):
            if len(generated)>=2 or not active():
                return False
            src = compile_slice(view,task.sites[atom.site],payload)
            if src is None or src==joint or src in generated:
                continue
            generated.add(src)
            if (probe(src,["statement_slice",str(atom.site)]) or {}).get("accepted"):
                return True
    return False
