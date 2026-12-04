"""Present alternative proof positions in source order, with their actual path conditions."""
from dataclasses import replace
import json

import connected_proof_sites as local
import dependency_request
import proof_dependencies as definitions

a = local.a


def bounded(items, budget):
    kept = []
    for item in dict.fromkeys(items):
        if item and len(item) <= budget:
            kept.append(item)
            budget -= len(item)
    return kept


def reported(search, issues):
    rows = []
    for issue in issues:
        spans = []
        for point in issue["spans"]:
            if not point["file_name"].replace("\\", "/").endswith("candidate.rs"):
                continue
            lo, hi = point["byte_start"], point["byte_end"]
            if 0 < hi-lo <= 350 and hi <= len(search.raw):
                spans.append(" ".join(search.raw[lo:hi].decode().split()))
        rows.append([issue["message"], bounded(spans, 420)])
    return rows[:3]


def task(search, verdict, initial):
    seed = initial or dependency_request.seed_task(search, verdict)
    if not seed:
        return None
    primary = seed.sites[0]
    body = a.arg(search.target.node, "body")
    pool = {s.key:s for s in [*a.sites(search), *seed.sites]}
    # A proof-mode block accepts general proof statements, including quantified statements.
    if primary.kind == "forall":
        primary = replace(primary, kind="proof", head="")
        pool = {primary.key:primary}
    statements = {n.start_byte:n for n in a.walk(body) if n.parent is not None and n.parent.type=="block"}
    errors = reported(search, verdict["issues"])
    words = a.logic.words(primary.syntax + " " + " ".join(primary.goals) + " " + json.dumps(errors))
    def priority(s):
        return (s.key != primary.key, s.kind != "value", -len(a.logic.words(s.syntax) & words),
                abs(s.start-primary.start), s.start)
    sites = sorted(sorted(pool.values(), key=priority)[:10], key=lambda s:(s.start, s.kind))
    points = local.issue_points(search, verdict["issues"])
    header = local.loops.analyze(search, local.loop_search.messages(verdict))
    rows = []
    for i, site in enumerate(sites):
        node = statements.get(site.start)
        at = body.descendant_for_byte_range(site.start, site.start+1)
        stmt = definitions.local_text(local.pre.unwrap_stmt(node)) if node is not None else site.syntax
        if len(stmt)>300:
            stmt = a.brief(node) if node is not None else site.syntax
        cells = dict(slot="S"+str(i), operation=site.kind, at=stmt[:300])
        guards = definitions.guards(at)
        if guards:
            cells["under"] = bounded(guards, 280)
        if header and header.loop.start_byte <= site.start < header.loop.end_byte:
            cells["in_loop"] = True
        if site.kind=="value":
            cells["type"] = site.shape
        if site.kind=="forall":
            cells["inside"] = site.head
        if node and any(node.start_byte<=offset<node.end_byte for offset, _, _ in points):
            needs = a.callee_needs(search, node)
            if needs:
                cells["callee_requires"] = bounded(needs, 430)
        rows.append(cells)
    def clauses(kind):
        raw = [" ".join(a.txt(n).split()) for n in a.j.clauses(search.target, kind)]
        return bounded(sorted(raw, key=lambda f:-len(words & a.logic.words(f))), 940)
    card = dict(parameters=search.target.params, result=search.target.result, requires=clauses("requires"),
                ensures=clauses("ensures"), reported=errors, positions=rows)
    # Bindings already in scope when the first displayed statement runs may have
    # been defined outside the window. Include only referenced definitions.
    graph = definitions.Definitions(search.target)
    external = []
    anchor = graph.at(primary.start)
    for name in sorted(primary.scope.keys() & words):
        for d in graph.slice(name, anchor):
            if not any(s.start==d.node.start_byte for s in sites):
                external.append(definitions.local_text(d.node))
    card["bindings"] = bounded(external, 480)
    if header:
        card["loop"] = dict(guard=header.guard, updates=header.updates, has_measure=header.existing_measure,
            invariants=bounded((a.txt(n) for c in local.loops.loop_clauses(header.loop, "invariant")
                               for n in c.named_children if n.type not in a.SKIP), 550))
    decls = []
    for name, decl, text in a.evidence(search, primary):
        if decl.mode=="spec" and decl.module!=search.target.module:
            b = a.arg(decl.node,"body")
            if b is None or b"open" not in decl.node.text[:b.start_byte-decl.node.start_byte].split():
                text = text.partition(" = ")[0]
        decls.append(text)
    card["available"] = bounded(decls, 1300)
    guide = ('Complete the reported Verus obligation along the indicated control-flow path. '
             'Return JSON {"sites":{"S0":"proof statements"},"invariants":["loop fact"],"measure":"loop variant"}. '
             'Omit unused keys. At a value position give only the initializer. At a before position write '
             'steps just before that statement. At a proof position give steps in proof mode. '
             'Supply related edits together when a fact must be established before it is used.\n')
    prompt = guide + json.dumps(card, ensure_ascii=False)
    if len(prompt)>7200:
        card.pop("bindings")
        card["available"] = bounded(decls, 550)
        prompt = guide + json.dumps(card,ensure_ascii=False)
    return local.Task(sites, header, prompt) if len(prompt)<=7200 else None
