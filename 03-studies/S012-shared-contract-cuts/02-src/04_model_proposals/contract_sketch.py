"""Bind a model's local proof sketch to its lexical scope and to the visible contracts it names."""
import re

import proposal_linking as linked

p, Plan, patch, words = linked.p, linked.Plan, linked.patch, linked.words
native = linked.local.previous


def sites(cat, target):
    result = linked.sites(cat,target)
    # Names in a macro body or a constant can lead outside a spec-function
    # call graph. Index only declarations in the masked caller's source.
    tree = p.rep.syntax().parse(cat.modules[target.file]).root_node
    extra = []
    for node in p.rep.walk(tree):
        if node.type not in ("macro_definition","const_item","enum_item","struct_item","type_item"):
            continue
        n = p.arg(node,"name")
        if n is None:
            continue
        name = n.text.decode()
        text = native.compact(node.text.decode())
        if len(text)<=3500:
            extra.append(native.Entry(name,name,text,(8,0,len(text),name)))
    for site in result:
        have = {e.name for e in site.entries}
        site.entries.extend(e for e in extra if e.name not in have)
    return result


def card(site):
    focus = words(" ".join([site.post,*site.givens,site.leaf]))
    declarations = [e for e in site.entries if e.rank[0]<8]
    chosen = []
    used = 0
    for e in declarations:
        if e.text not in chosen and used+len(e.text)<=4300:
            chosen.append(e.text)
            used += len(e.text)
            if len(chosen)==10:
                break
    rest = [e for e in site.entries if e.text not in chosen]
    menu = sorted(rest,key=lambda e:(e.name not in focus,e.rank))
    message = ["Give the missing local Verus proof. Return a rust fence with ghost statements. "
        "You can instead give a Boolean cut fence and its derive and use statement fences. "
        "Use a caller fence containing yes if your code proves the original postcondition at function scope. "
        "A measure fence adds decreases. A helper fence declares a fresh proof fn. "
        "To see a definition or a lemma signature, send a read fence with its name.",
        site.owner, "Requires / guards: "+" ; ".join(site.givens), "Original: "+site.post,
        "Local bindings: "+", ".join(k+(": "+v if v else "") for k,v in site.scope.items()),
        "Local goal: "+site.leaf, *chosen]
    if menu:
        message.append("Available names: "+", ".join(dict.fromkeys(e.path for e in menu[:28])))
    return "\n".join(message), menu


LABELS = {"cut","derive","use","helper","caller","measure","read","rust","verus"}
FENCE = chr(96)*3
BLOCK = re.compile(r"(?ms)^[ \t]*"+FENCE+r"([^\r\n]*)\r?\n(.*?)^[ \t]*"+FENCE+r"[ \t]*(?=\r?$)")


def normalize(reply):
    pieces = []
    end = 0
    for match in BLOCK.finditer(reply or ""):
        labels = [v for v in re.findall(r"[a-z]+",match[1].lower()) if v in LABELS]
        # Markdown heading immediately above a language-only code block.
        prefix = (reply[end:match.start()].rstrip().splitlines() or [""])[-1]
        header = re.fullmatch(r"[\s*#:0-9.)-]*(cut|derive|use|helper|caller|measure|read)"
                              r"(?:\s*\([^)]{0,40}\))?[\s*:.-]*",prefix,re.I)
        tag = next((v for v in labels if v not in ("rust","verus")),None)
        tag = tag or (header[1].lower() if header else None) or next(iter(labels),"rust")
        pieces.append(FENCE+tag+"\n"+match[2].strip()+"\n"+FENCE)
        end = match.end()
    return "\n".join(pieces)


def plans(site, reply):
    normalized = normalize(reply)
    out = linked.plans(site,normalized)
    parts = sections(normalized)
    cut = parts.get("cut","")
    if cut.startswith("{") and cut.endswith("}") and not native.TRUST.search(cut):
        # Preserve block-local lets. Verus type checks that the resulting block has type bool.
        statement = "assert("+cut+") by {\n"+parts.get("derive","")+"\n}\n"+parts.get("use","")
        tail = FENCE+"rust\n"+statement+"\n"+FENCE
        out.extend(linked.plans(site,normalized+"\n"+tail))
    if "rust" in parts or "verus" in parts:
        # A postcondition can be solved either in the projected scope or the
        # enclosing caller. Enumerate both when a projection introduced binders.
        if site.operations and "caller" not in parts:
            out.extend(linked.plans(site,normalized+"\n"+FENCE+"caller\nyes\n"+FENCE))
    return list(dict.fromkeys(out))


def sections(reply):
    return native.sections(normalize(reply))
