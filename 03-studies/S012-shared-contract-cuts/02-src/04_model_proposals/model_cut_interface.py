"""Project model sketches to a single assertion or instantiated callee precondition."""
from dataclasses import dataclass
from itertools import zip_longest
import re

import scoped_proof_graft as graft

rel, parser = graft.rel, graft.p
syntax = rel.engine.local
MARK = "/*__local_derivation__*/"
SLOT = "__S012_STATEMENT__"


@dataclass(frozen=True)
class Cut:
    context: str
    statement: str
    relation: str
    measure: str
    helper: str
    source: int

    def plan(self, insert):
        return rel.Plan(self.context.replace(SLOT, self.statement.replace(MARK, insert)),
                        self.measure, self.helper)


def actions(node):
    return [c for c in node.named_children if c.type not in ("line_comment", "block_comment", "attribute_item")]


def uniform(text):
    return re.sub(r"\s+", "", text).strip("(),;")


def callee_premises(search, expr):
    fn = parser.arg(expr, "function")
    args = parser.arg(expr, "arguments")
    if fn is None or args is None:
        return
    path = fn.text.decode()
    if not re.fullmatch(r"(?:\w+::)*\w+", path):
        return
    name = path.split("::")[-1]
    for decl in search.cat.byname.get(name, ()):
        if decl.mode != "proof" or decl is search.target or len(decl.params) != len(args.named_children):
            continue
        subs = dict(zip(decl.params, ["("+a.text.decode()+")" for a in args.named_children]))
        conditions = []
        for node in parser.clause(decl.node, "requires"):
            # A binder or field sharing a formal spelling requires scoped substitution.
            # Leave this instance outside the finite fragment when that occurs.
            if any(n.type in ("closure_parameters","parameters","let_declaration") or
                   n.type == "field_identifier" and n.text.decode() in subs for n in parser.rep.walk(node)):
                break
            src = node.text
            for ident in reversed([n for n in parser.rep.walk(node) if n.type=="identifier" and n.text.decode() in subs]):
                i, j = ident.start_byte-node.start_byte, ident.end_byte-node.start_byte
                src = src[:i]+subs[ident.text.decode()].encode()+src[j:]
            conditions.append(src.decode())
        else:
            if conditions:
                yield " && ".join("("+v+")" for v in conditions)


def cuts_for(search, answer, turn):
    decoded = rel.lexical.edits(answer, search.target)
    body = next((decoded[k] for k in ("plan","rust","step") if decoded.get(k)), "")
    if not body or SLOT in body or MARK in body:
        return []
    plan = rel.Plan(body.replace("/*?*/",""), decoded.get("measure",""), decoded.get("helper",""))
    raw, root = graft.parse_plan(plan)
    if root is None or root.has_error:
        return []
    goals = {uniform(c.text.decode()) for c in parser.clause(search.target.node,"ensures")}
    candidates = []
    for stmt in actions(root):
        expr = stmt.named_children[0] if stmt.type=="expression_statement" and stmt.named_children else stmt
        variants = []
        if expr.type in ("assert_expression","assert_by_expression","assert_by_block_expression"):
            condition = expr.named_children[0].text.decode()
            if uniform(condition) not in goals:
                variants.append((condition, "assert("+condition+") by { "+MARK+" }"))
        elif expr.type == "call_expression":
            for condition in callee_premises(search, expr):
                variants.append((condition, "assert("+condition+") by { "+MARK+" }\n"+stmt.text.decode()))
        elif expr.type == "assert_forall_expression":
            block = next((c for c in expr.named_children if c.type=="block"), None)
            if block:
                head = raw[expr.start_byte:block.start_byte].decode().strip()
                variants.append((head, head+" { "+MARK+" }"))
        prior = raw[root.start_byte+1:stmt.start_byte].decode().strip()
        later = raw[stmt.end_byte:root.end_byte-1].decode().strip()
        for condition, statement in variants:
            for pieces in ((prior,SLOT,later), (SLOT,), (prior,SLOT), (SLOT,later)):
                ctx = "\n".join(x for x in pieces if x)
                candidates.append(Cut(ctx,statement,condition,plan.measure,plan.helper,turn))
    return candidates


def space(search, replies, limit=20):
    # Short continuations come first. Round-robin protects independently proposed relations.
    per_turn = [sorted(cuts_for(search,r,i), key=lambda c:len(c.context)) for i,r in enumerate(replies)]
    seen = set()
    for group in zip_longest(*per_turn):
        for c in group:
            if c is None:
                continue
            k = c.plan("")
            if k not in seen:
                seen.add(k)
                yield c
                if len(seen) >= limit:
                    return


def card(search, cut):
    ctx = cut.context.split(SLOT)[0]
    if len(ctx)>850 or len(cut.relation)>1050:
        return None
    head = search.target.node
    pre = [v.text.decode() for v in parser.clause(head,"requires")]
    scope = ", ".join(n+": "+t for n,t in search.target.params.items())
    if len(scope)>700:
        return None
    words = rel.words(cut.relation + " " + ctx)
    facts = sorted(pre, key=lambda x:-len(words & rel.words(x)))
    selected = []
    for f in facts:
        if sum(map(len,selected))+len(f)<=750:
            selected.append(f)
    named = []
    for d in search.cat.decls:
        if d is search.target or d.library or d.name not in words or d.mode not in ("spec","proof"):
            continue
        path = search.cat.call_owner(d,search.target)
        if path:
            text = rel.engine.view.native.source_entry(d,path)
            named.append((d.name,text))
    decls = []
    for _, text in sorted(set(named),key=lambda x:(len(x[1]),x[0])):
        if sum(map(len,decls))+len(text)<=1550:
            decls.append(text)
    return "\n".join(x for x in (
        "Give ghost statements in a single step fence to establish this local assertion. "
        "For a quantified assertion, the binders and implication premise are already in scope.",
        "Variables: "+scope, *selected, ctx, *decls, "Prove: "+cut.relation) if x)
