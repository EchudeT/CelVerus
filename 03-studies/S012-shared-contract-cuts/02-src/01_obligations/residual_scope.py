"""Localize a verifier obligation inside a model proposal and enumerate lexical proof edits."""
from dataclasses import dataclass
import re

import proposal_linking as linked

p = linked.p
syntax = linked.local.previous
ERROR = re.compile(r"(?m)^error(?:\[[^\]]+\])?: ([^\n]+)")
LOCATION = re.compile(r"(?:-->|:::)\s+candidate\.rs:(\d+):(\d+)")


@dataclass(frozen=True)
class Hole:
    lo: int
    hi: int
    statement: str
    prefix: str
    goal: str
    diagnostic: str
    rank: tuple


def statements(block):
    return [n for n in block.named_children if n.type not in
            ("line_comment", "block_comment", "attribute_item")]


def marked_errors(diagnostic):
    parts = list(ERROR.finditer(diagnostic))
    errors = []
    for i, match in enumerate(parts):
        part = diagnostic[match.start():parts[i+1].start() if i+1 < len(parts) else None]
        if locations := LOCATION.findall(part):
            errors.append((match[1], [int(line)-1 for line, _ in locations], part[:1050]))
    return errors


def localize(body, body_line, diagnostic, post):
    """A location in an immutable postcondition falls back to the exit of the caller."""
    head = b"verus! { proof fn wrapper() {\n"
    data = body.encode()
    root = p.rep.syntax().parse(head + data + b"\n} }").root_node
    wrapper = next(n for n in p.rep.walk(root) if n.type == "function_item")
    top = p.arg(wrapper, "body")
    errors = marked_errors(diagnostic)
    if not errors:
        return None
    title, lines, detail = errors[0]
    blocks = [n for n in p.rep.walk(top) if n.type == "block"]
    chosen, site = None, top
    for line in lines:
        pos = line - body_line + 1
        hits = [(n, b) for b in blocks for n in statements(b)
                if n.start_point[0] <= pos <= n.end_point[0]]
        if hits:
            chosen, site = min(hits, key=lambda v:v[0].end_byte-v[0].start_byte)
            break
    lo = chosen.start_byte-len(head) if chosen else len(data)
    hi = chosen.end_byte-len(head) if chosen else lo
    # A nested declaration's own contracts belong to a separate scope. The
    # parent remains a valid replacement site for a malformed helper declaration.
    if lo < 0 or hi > len(data):
        return None
    context = []
    child = chosen
    cur = site
    while cur is not None and cur != wrapper:
        if cur.type == "block":
            cutoff = child.start_byte if child is not None else cur.end_byte
            prior = [syntax.compact(n.text.decode())[:320] for n in statements(cur)
                     if n.end_byte <= cutoff]
            context[0:0] = prior[-6:]
        elif cur.type == "function_item":
            inner = p.arg(cur, "body")
            context.insert(0, cur.text[:inner.start_byte-cur.start_byte].decode().strip())
            break
        elif child is not None and child.type == "block":
            header = cur.text[:child.start_byte-cur.start_byte].decode().strip()
            if header:
                context.insert(0, header[-400:])
        child, cur = cur, cur.parent
    text = data[lo:hi].decode()
    semantic = any(w in title for w in ("assertion failed", "postcondition not satisfied",
                                         "precondition not satisfied", "decreases not satisfied"))
    return Hole(lo, hi, text, "\n".join(context)[-1600:], post, detail,
                (int(semantic), -len(errors)))


def evidence(hole, entries, references=()):
    focus = linked.words(hole.statement+" "+hole.goal+" "+hole.diagnostic)
    adjacent = linked.words(hole.prefix)
    explicit = set(references)
    ranked = sorted(entries, key=lambda e: (e.name not in explicit and e.path not in explicit,
                    e.name not in focus, e.name not in adjacent, e.rank))
    out = []
    size = 0
    for e in ranked:
        if out and size + len(e.text) > 3600:
            continue
        if e.text not in out:
            line = e.text[:3000]
            out.append(line)
            size += len(line)
        if len(out) >= 9:
            break
    return "\n".join(out)


def question(site, hole, entries):
    return "\n".join(("Complete this local Verus proof obligation. Give a fenced rust block of ghost "
        "statements. The compiler will try them before and in place of the selected statement. "
        "For an assertion you may give just the proof of that assertion. Use a read fence for up to three "
        "exact declaration names if needed.", site.owner, "Requires / local guards: "+" ; ".join(site.givens),
        "Function postcondition: "+site.post, "Lexical proof context:", hole.prefix,
        "Selected statement (empty means function exit):", hole.statement[:2200],
        "Verifier:", hole.diagnostic, "Relevant declarations:", evidence(hole, entries)))


def edits(body, hole, reply):
    blocks = syntax.sections(reply)
    code = syntax.clean_stmts(blocks.get("rust", blocks.get("verus", "")))
    if not code:
        return []
    raw = body.encode()
    left, right = raw[:hole.lo].decode(), raw[hole.hi:].decode()
    picked = hole.statement
    options = []
    if picked.startswith("assert(") and picked.rstrip().endswith(");"):
        options.append(picked.rstrip()[:-1]+" by {\n"+code+"\n}")
    options.extend((code+"\n"+picked, code))
    return list(dict.fromkeys(left+"\n"+alt+"\n"+right for alt in options))
