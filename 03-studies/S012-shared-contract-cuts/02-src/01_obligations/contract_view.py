"""Expose masked caller contracts on demand and lower one local proof response into linkable plans."""
from collections import Counter
from dataclasses import replace
import math
import re

import contract_sketch as sketch

p = sketch.p
native = sketch.native
FENCE = sketch.FENCE


def entries(cat,target,site):
    visible=native.factor.j.visible_transport.Catalog(cat)
    table={(e.path,e.text):e for e in site.entries}
    for d in cat.decls:
        if d is target or d.library or d.mode not in ("proof","spec"):
            continue
        path=visible.call_owner(d,target)
        if not path:
            continue
        text=native.source_entry(d,path)
        table.setdefault((path,text),native.Entry(d.name,path,text,(7,0,len(text),path)))
    return list(table.values())


class Index:
    def __init__(self, declarations):
        self.pool=declarations
        self.tokens=[sketch.words(e.text) for e in declarations]
        counts=Counter(w for token_set in self.tokens for w in token_set)
        self.weights={w:math.log1p(len(declarations)/n) for w,n in counts.items()}

    def select(self, text, limit, size):
        words=sketch.words(text)
        def rank(i):
            e=self.pool[i]
            tokens=self.tokens[i]
            return (e.path in words or e.name in words,
                    sum(self.weights[w] for w in sorted(words&tokens))/math.log(8+len(tokens)),
                    -e.rank[0], -len(e.text), e.path)
        chosen=[]
        total=0
        for i in sorted(range(len(self.pool)),key=rank,reverse=True):
            e=self.pool[i]
            if any(v.path==e.path and v.text==e.text for v in chosen):
                continue
            if total+len(e.text)>size:
                continue
            chosen.append(e)
            total+=len(e.text)
            if len(chosen)==limit:
                break
        return chosen


def contract(target,site):
    body=p.arg(target.node,"body")
    clause=next(n for n in p.rep.walk(target.node) if n.type=="ensures_clause")
    data=target.node.text[:body.start_byte-target.node.start_byte]
    lo,hi=clause.start_byte-target.node.start_byte,clause.end_byte-target.node.start_byte
    return (data[:lo]+("ensures "+site.post+",\n").encode()+data[hi:]).decode().strip()


def question(target,site,index):
    goal=contract(target,site)
    visible=index.select(site.post+" "+" ".join(site.givens),12,5200)
    return "\n".join(["Fill the marked local Verus proof body. Return a rust fence of ghost statements. "
        "To inspect related declarations first, use a read fence with symbol names or a short phrase. "
        "A measure fence supplies a decreases expression. A helper fence may contain a private proof fn.",
        "Enclosing scope: "+site.owner, goal+"\n{ /* proof hole */ }",
        "Declarations in scope:", *(e.text for e in visible)])


def proposals(site,target,reply):
    normalized=sketch.normalize(reply)
    sec=sketch.sections(normalized)
    code=sec.get("rust",sec.get("verus",""))
    alternatives=[normalized]
    if code and "fn " in code:
        root=p.rep.syntax().parse(("verus! {\n"+code+"\n}").encode()).root_node
        top=next((n for n in p.rep.walk(root) if n.type=="function_item" and p.arg(n,"name") is not None
                  and p.arg(n,"name").text.decode()==target.name),None)
        if top is not None and (body:=p.arg(top,"body")) is not None:
            tail=FENCE+"rust\n"+body.text[1:-1].decode()+"\n"+FENCE
            metric=p.clause(top,"decreases")
            if metric:
                tail+="\n"+FENCE+"measure\n"+", ".join(n.text.decode() for n in metric)+"\n"+FENCE
            alternatives.insert(0,normalized+"\n"+tail)
    caller=FENCE+"caller\nyes\n"+FENCE
    options=[]
    for a in alternatives:
        options.extend(sketch.linked.plans(site,a+"\n"+caller))
    owner=target.owner
    if owner:
        for choice in list(options):
            # Verus reveal/hide needs the concrete impl owner even when ordinary calls accept Self.
            rewritten=re.sub(r"(\b(?:reveal|hide|reveal_with_fuel)\s*\(\s*)Self::",
                             lambda m:m[1]+owner+"::",choice.body)
            if rewritten!=choice.body:
                options.append(replace(choice,body=rewritten))
    return list(dict.fromkeys(options))
