"""Build one local edit from a masked function and Verus source spans."""
from dataclasses import replace
from itertools import zip_longest
import json
import re

import anchored_proof_edits as edits
import early_relation_choice as relations


def errors(verdict):
    """Keep source lines for the reported obligation, excluding warnings and library spans."""
    found = []
    for block in re.split(r"(?m)(?=^(?:error(?:\[|:)|warning(?:\[|:)|note:))", verdict["diagnostic"]):
        if not block.startswith("error") or block.startswith("error: aborting"):
            continue
        spans = re.split(r"(?m)^\s*(?:-->|:::)\s*", block)
        lines = set()
        for span in spans[1:]:
            m = re.match(r"candidate\.rs:(\d+):\d+", span)
            if m:
                lines.add(int(m[1]))
                lines.update(int(i) for i in re.findall(r"(?m)^\s*(\d+)\s*\|", span))
        found.append((block.splitlines()[0], sorted(lines)))
    return found


def line_at(search, pos):
    return search.raw.count(b"\n", 0, pos) + 1


def focus(search, issues, existing):
    t = search.target
    body = edits.arg(t.node, "body")
    posts = list(edits.j.clauses(t, "ensures"))
    lines = set(n for _, group in issues for n in group)
    goal = next((n for n in posts if any(n.start_point[0]+1 <= i <= n.end_point[0]+1 for i in lines)),
                next(iter(posts), None))
    goals = (edits.txt(goal),) if goal is not None else ()
    if body is None:
        return None
    if t.mode == "proof":
        scope = edits.bound_params(t.params)
        children = [n for n in body.named_children if n.type not in edits.SKIP]
        if len(children) == 1 and re.fullmatch(rb"(?:[\w:]+::)?(?:arbitrary|proof_from_false)\s*\(\s*\)", children[0].text):
            item = children[0]
            return edits.Site("value", item.start_byte, item.end_byte, edits.txt(item), scope, goals, 0,
                              shape=t.result)
        if children or not goals:
            return None
        quantified = next((s for s in existing if s.kind == "forall" and s.goals == goals), None)
        if quantified:
            return quantified
        return edits.Site("proof", body.end_byte-1, body.end_byte-1, "", scope, goals, 0)

    # A failing callee precondition points to its actual call. A postcondition can point
    # to a return site while depending on an earlier erased ghost initializer.
    first_lines = next((set(group) for msg, group in issues if "precondition" in msg), set())
    def priority(s):
        return (line_at(search, s.start) in first_lines, s.kind == "value" and s.rank >= 90,
                line_at(search, s.start) in lines, s.rank, -s.start)
    site = max(existing, key=priority, default=None)
    if site and site.goals and tuple(edits.txt(n) for n in posts) == site.goals and goals:
        return replace(site, goals=goals)
    return site


def round_robin(*streams):
    for group in zip_longest(*streams):
        yield from (item for item in group if item is not None)


def candidates(search, site, decls):
    instantiated = edits.static(search, site, decls)
    if site.kind == "value":
        yield from instantiated
        return
    goal = site.goals[0] if site.goals else ""
    visible = ("reveal(" + path + ");" for path, decl, _ in decls if decl.mode == "spec")
    checks = []
    if site.kind == "forall":
        checks.append("")
    elif goal and site.kind == "proof":
        checks.append("assert(" + goal + ");")
        if re.search(r"(?:<<|>>|\^|\b(?:u8|u16|u32|u64)\b)", goal):
            checks.append("assert(" + goal + ") by (bit_vector);")
    yield from dict.fromkeys(round_robin(instantiated, visible, checks))


def prompt(search, site, decls):
    symbols = relations.features(" ".join([site.syntax, *site.goals]))
    facts = sorted((edits.txt(n) for n in edits.j.clauses(search.target, "requires")),
                   key=lambda f: -len(symbols & relations.features(f)))
    job = "one initializer or return expression" if site.kind == "value" else "at most two local proof statements"
    facts = [f for f in facts if len(f) <= 420][:3]
    # Keep complete formulas. An oversized obligation is recorded as unrepresentable.
    if any(len(g) > 900 for g in site.goals[:1]) or not site.goals:
        return None
    card = dict(operation=job, goal=site.goals[0], variables=site.scope,
                assumptions=facts, at=site.syntax, preceding=site.previous,
                declarations=[x[2] for x in decls[:3]])
    if site.head:
        card["inside"] = site.head
    if site.shape:
        card["expected_type"] = site.shape
    if site.fields:
        card["fields"] = site.fields
    if len(json.dumps(card, ensure_ascii=False)) > 4200:
        return None
    return ("Fill this single Verus proof site. Return JSON {\"alternatives\":[\"...\"]}, up to two alternatives. "
            "Use ?name for any in-scope variable of the same type as name. The program instantiates it. "
            "Use existing declarations; preserve the code around this site.\n" + json.dumps(card, ensure_ascii=False))


def render(search, site, value):
    if site.kind == "proof":
        # Reuse the same edit admissibility checks, then emit the statements in proof mode.
        anchor = replace(site, kind="before")
        if not edits.materialize(search, [edits.edit(anchor, value)], [anchor]):
            return None
        return (search.raw[:site.start] + ("\n" + value + "\n").encode() + search.raw[site.end:]).decode()
    return edits.materialize(search, [edits.edit(site, value)], [site])


def model_candidates(answer, site):
    try:
        parsed = json.loads(re.sub(r"^\x60\x60\x60(?:json)?\s*|\s*\x60\x60\x60$", "", answer.strip()))
    except ValueError:
        return
    if not isinstance(parsed, dict) or not isinstance(parsed.get("alternatives"), list):
        return
    parsed["alternatives"] = parsed["alternatives"][:2]
    for value in edits.proposals(json.dumps(parsed), site):
        if site.kind != "value":
            block = edits.logic.p.rep.syntax().parse(("verus! { proof fn t() {" + value + "} }").encode()).root_node
            fn = next((n for n in edits.walk(block) if n.type == "function_item"), None)
            body = edits.arg(fn, "body") if fn is not None else None
            if body is None or not 1 <= sum(n.type not in edits.SKIP for n in body.named_children) <= 2:
                continue
        yield value
