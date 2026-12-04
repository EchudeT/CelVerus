"""Treat a model-proposed proof lemma as a new obligation with a checked lexical dependency closure."""
from dataclasses import dataclass, replace
import re

import open_obligation as previous

p = previous.p
Plan = previous.Plan
sites, sections, patch = previous.sites, previous.sections, previous.patch
words = previous.words


@dataclass(frozen=True)
class Helper:
    name: str
    text: str
    header: str
    body: str
    references: frozenset


def references(node):
    return frozenset(n.text.decode() for n in p.rep.walk(node)
                     if n.type in ("identifier","type_identifier","field_identifier"))


def helpers(reply):
    blocks = [content for kind,content in previous.SECTIONS.findall(reply or "") if kind.lower()=="helper"]
    if not blocks:
        return {}
    raw = "\n".join(blocks)
    if previous.TRUST.search(raw):
        raise ValueError("trusted operation in helper")
    prefix = b"verus! {\n"
    tree = p.rep.syntax().parse(prefix+raw.encode()+b"\n}").root_node
    result = {}
    spans = []
    for node in p.rep.walk(tree):
        if node.type!="function_item":
            continue
        lo,hi=node.start_byte-len(prefix),node.end_byte-len(prefix)
        if any(begin<=lo<end for begin,end in spans):
            continue
        name, body = p.arg(node,"name"),p.arg(node,"body")
        if not name or not body:
            raise ValueError("helper needs a signature and a checked body")
        code = node.text.decode()
        header = node.text[:body.start_byte-node.start_byte].decode().strip()
        if not re.match(r"^proof\s+fn\s",header) or name.text.decode() in result:
            raise ValueError("helpers must be distinctly named private proof functions")
        k = name.text.decode()
        result[k] = Helper(k,code,header,body.text[1:-1].decode(),references(node))
        spans.append((lo,hi))
    external = raw.encode()
    for lo,hi in sorted(spans,reverse=True):
        external = external[:lo]+external[hi:]
    if not result or external.strip():
        raise ValueError("helper block contains an additional item")
    return result


def closure(body, declarations):
    if not declarations:
        return []
    region = p.rep.syntax().parse(("verus! { proof fn site() {\n"+body+"\n} }").encode()).root_node
    wrapper = next(n for n in p.rep.walk(region) if n.type=="function_item")
    used = references(p.arg(wrapper,"body")) & declarations.keys()
    todo = list(used)
    while todo:
        discovered = declarations[todo.pop()].references & (declarations.keys() - used)
        used.update(discovered)
        todo.extend(discovered)
    # Local items are mutually visible regardless of source order. Verus still checks termination.
    return [h for k,h in declarations.items() if k in used]


def with_helpers(body, declarations):
    selected = closure(body,declarations)
    return "\n".join([*(h.text for h in selected),body]) if selected else body


def card(site):
    q,menu=previous.card(site)
    rule=("You may introduce fresh parametric proof lemmas in fenced helper blocks (one or more complete "
          "private proof fn declarations). A helper can have its own requires, ensures and decreases. "
          "Call it from derive, use or a caller-level rust block. You may leave a needed helper body {} "
          "to request a separate local derivation; its contract will still be verified.")
    return rule+"\n"+q,menu


def plans(site,reply):
    try:
        declarations=helpers(reply)
    except ValueError:
        return []
    occupied = set(site.scope) | {e.name for e in site.entries}
    if occupied & declarations.keys() or any(re.search(r"\bfn\s+"+re.escape(n)+r"\b",site.owner) for n in declarations):
        return []
    return [replace(plan,body=with_helpers(plan.body,declarations),
                    without_cut=with_helpers(plan.without_cut,declarations))
            for plan in previous.plans(site,reply)]


def helper_question(helper, previous_card, dependencies):
    keys=helper.references
    evidence=[line for line in previous_card.splitlines() if " | " in line and
              (words(line.split(" | ",1)[0]) & keys)]
    context=[v.header for n,v in dependencies.items() if n in keys and n!=helper.name]
    return "\n".join(["Fill the body of this new local Verus proof lemma. Return only ghost statements "
                      "in one rust fence. Recursion must use the given decreases measure.",helper.header,
                      *context,*evidence])


def fill(reply,helper,block):
    code=previous.clean_stmts(block)
    if not code:
        return reply
    filled=helper.header+"\n{\n"+code+"\n}"
    return reply.replace(helper.text,filled,1)


def unresolved(reply):
    declarations=helpers(reply)
    sections_=previous.sections(reply)
    body="\n".join(sections_.get(k,"") for k in ("derive","use","cut","rust","verus"))
    return [h for h in closure(body,declarations) if not h.body.strip()],declarations
