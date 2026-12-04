"""Prepare executable proof obligations from the control-flow tree and detect redundant reads."""
from difflib import unified_diff
from time import monotonic
import shared_relation_search as search


def prefix(view, verifier, started):
    headers, sites = search.edits_for(view)
    lines = []
    for key, h in headers.items():
        lines.append(f"{key} guard {h.guard}; updates {h.updates}; inferred bound {h.bound}; decreases {h.measure}")
    for site in sites.values():
        if site.kind == "value":
            lines.append("Ghost value to supply at " + site.syntax[:180] + " after " + site.previous[:90])
    rec = dict(task=None, branch="loop" if headers else "state", requests=0, tokens=0, checks=[],
               accepted=False, status="scored", program_context="\n".join(lines)[:1800])
    for src in search.automatic(view, ([], headers, sites)):
        if not src or src == view.original:
            continue
        v = verifier(view.original, src, 15)
        rec["checks"].append(dict(origin="program", accepted=v["accepted"]))
        if v["accepted"]:
            rec.update(accepted=True, patch="".join(unified_diff(view.original.splitlines(True),
                       src.splitlines(True), "input.rs", "proved.rs")))
            break
    rec["seconds"] = monotonic() - started
    return rec


def redundant_read(task, step, previous, current):
    if step["checks"] or not step["requested_reads"] or not previous:
        return False
    # Both packets have the same unchanged target, body and diagnostic on a read-only step.
    def declarations(packet):
        return {record for record in packet.split("\n\n") if record}
    return declarations(current) <= declarations(previous)
