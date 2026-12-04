"""Search subsets of one model proposal, using native spans to order deletions."""
from dataclasses import dataclass
from heapq import heappop, heappush
from itertools import count
from pathlib import PurePath

import connected_site_edits as edits


@dataclass(frozen=True)
class Atom:
    kind: str
    site: object
    text: str


def atoms(task, reply):
    result = []
    for site, value in edits.pieces(reply, task, all_invariants=True):
        if site == "header":
            measure, formulas = value
            if measure:
                result.append(Atom("measure", None, measure))
            result.extend(Atom("invariant", None, f) for f in dict.fromkeys(formulas))
        else:
            result.append(Atom("site", site, value))
    return result


def render(context, selected):
    search, task, inherited_measure = context
    measure = inherited_measure
    formulas = []
    sites = []
    for atom in selected:
        if atom.kind == "measure":
            measure = atom.text
        elif atom.kind == "invariant":
            formulas.append(atom.text)
        else:
            sites.append((atom.site, atom.text))
    if measure or formulas:
        sites.append(("header", (measure, tuple(formulas))))
    return edits.render(search, task, sites, persistent_ghost=True) if sites else search.original


def inserted_span(full, reduced):
    """Find the changed byte interval with a common prefix and disjoint common suffix."""
    if full == reduced:
        return None
    size = min(len(full), len(reduced))
    start = next((i for i in range(size) if full[i] != reduced[i]), size)
    suffix = next((i for i in range(size - start) if full[-1-i] != reduced[-1-i]), size - start)
    return start, len(full) - suffix


def diagnostic_spans(issues):
    for issue in issues:
        for span in issue["spans"]:
            if PurePath(span["file_name"].replace("\\", "/")).name != "candidate.rs":
                continue
            # An unrelated enclosing control-flow span often covers an entire block.
            # A labelled secondary span can point precisely to the failed invariant.
            if span["is_primary"] or span.get("label"):
                yield span["byte_start"], span["byte_end"]


def search(view, task, reply, original, probe, active):
    """Each state is a base and a subset. No solver rejection is a logical pruning rule."""
    pool = atoms(task, reply)
    if not pool:
        return
    contexts = [(view, task, "")]
    clean = edits.original_sites(view, task, original)
    if clean:
        contexts.append((original, *clean))
    pending = []
    order = count()
    seen = set()
    def enqueue(base, keys, priority):
        if keys and (base, keys) not in seen:
            seen.add((base, keys))
            heappush(pending, (priority, next(order), base, keys))
    full = tuple(range(len(pool)))
    for base in range(len(contexts)):
        enqueue(base, full, 0)
    expanded = 0
    while pending and expanded < 64 and active():
        expanded += 1
        _, _, base, keys = heappop(pending)
        context = contexts[base]
        def source(indices):
            return render(context, (pool[i] for i in indices))
        current = source(keys)
        spans = []
        if current is not None:
            labels = ["subset", "original" if base else "frontier", *[str(k) for k in keys]]
            verdict = probe(current, labels)
            if verdict:
                if verdict["accepted"]:
                    return
                spans = list(diagnostic_spans(verdict["issues"]))
        if len(keys) == 1 or not active():
            continue
        blamed = set()
        raw = current.encode() if current is not None and spans else None
        for key in keys:
            child = tuple(k for k in keys if k != key)
            if raw is not None:
                other = source(child)
                interval = inserted_span(raw, other.encode()) if other is not None else None
                if interval:
                    lo, hi = interval
                    if any(lo <= a < hi or lo < b <= hi for a, b in spans):
                        blamed.add(key)
            enqueue(base, child, 2 if key in blamed else 4 + len(full) - len(child))
        if blamed:
            enqueue(base, tuple(k for k in keys if k not in blamed), 1)
