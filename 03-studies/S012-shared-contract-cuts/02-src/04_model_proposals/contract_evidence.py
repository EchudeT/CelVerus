"""Pack helper contracts and their supporting facts under the existing proof-card budget."""
from collections import Counter
from math import log1p
import json
import re

import connected_proof_sites as local

a = local.a
WORD = re.compile(r"[A-Za-z_]\w*")
STOP = set("assert requires ensures let mut fn pub proof spec Self self int nat usize true false forall exists trigger auto implies bool old as by int u64".split())


def words(s):
    return set(WORD.findall(s)) - STOP


def flat(node):
    return " ".join(node.text.decode().split())


def facts(decl, role):
    return [flat(n) for n in a.j.clauses(decl, role)]


def pack(search, prompt):
    guide, sep, payload = prompt.partition("\n")
    if not sep or not guide.startswith("Complete the reported Verus obligation"):
        return prompt
    card = json.loads(payload)
    query = words(" ".join(card["ensures"]) + " " + json.dumps(card["reported"]))
    entry = facts(search.target, "requires")
    root = search.target.node
    while root.parent:
        root = root.parent
    # The local file is already the repository slice that the outer system admitted.
    # Libraries keep the existing evidence channel. This pass indexes in-file producers.
    items = []
    definitions = {}
    for d in search.cat.decls:
        if d.library or d.node.start_byte == search.target.node.start_byte:
            continue
        if d.mode == "spec":
            body = a.arg(d.node, "body")
            if body is not None and (d.module == search.target.module or b"open" in d.node.text[:body.start_byte-d.node.start_byte].split()):
                definitions.setdefault(d.name, []).append((d.key, flat(body)))
        elif d.mode == "proof" or any(n.text == b"axiom" for n in d.node.named_children):
            header = d.key + "(" + ", ".join(k+": "+v for k,v in d.params.items()) + ")"
            if d.result:
                header += " -> "+d.result
            items.append((header, facts(d,"requires"), facts(d,"ensures")))
    for n in a.walk(root):
        if n.type != "const_item":
            continue
        name = a.arg(n,"name")
        if name is None:
            continue
        definitions.setdefault(flat(name),[]).append((flat(name),flat(n)))
    frequency = Counter()
    for _,req,ens in items:
        frequency.update(words(" ".join(req+ens)))
    weight = lambda sym: log1p((len(items)+1)/(frequency[sym]+1))
    # Expand predicates by at most two definition edges; retain discounted provenance.
    seeds = {key:1. for key in query}
    for key in words(" ".join(entry)):
        seeds.setdefault(key,.35)
    for _ in range(2):
        prior = dict(seeds)
        for key,score in prior.items():
            for _,body in definitions.get(key,()):
                for term in words(body):
                    seeds[term]=max(seeds.get(term,0),score*.5)
    def overlap(terms):
        return sum(weight(t)*seeds.get(t,0) for t in sorted(terms))
    options=[]
    for header,req,ens in items:
        effects=words(" ".join(ens))
        gain=overlap(effects)
        if gain:
            options.append((gain/max(1,len(effects))**.5,header,req,ens))
    options.sort(key=lambda x:(-x[0],x[1]))
    original=card["available"]
    card["available"]=[]
    card["requires"]=[]
    def admit(key, text, limit):
        if text and text not in card[key] and sum(len(x) for x in card[key])+len(text)<=limit:
            card[key].append(text)
            return True
        return False
    # Encode exact assumption matches by reference, leaving budget for distinct premises.
    slots={v:f"R{i}" for i,v in enumerate(entry)}
    useful=Counter(x for _,_,req,_ in options[:4] for x in req)
    chosen=set()
    while True:
        left=[(i,v) for i,v in enumerate(entry) if slots[v] not in chosen and
              sum(map(len,card["requires"]))+len(slots[v])+2+len(v)<=940]
        if not left:
            break
        def marginal(iv):
            i,v=iv
            return (useful[v]*2 + overlap(words(v)-covered)/max(1,len(words(v)))**.5,-i)
        covered=words(" ".join(card["requires"]))
        i,v=max(left,key=marginal)
        chosen.add(slots[v])
        admit("requires",slots[v]+" "+v,940)
    def display(option):
        _,head,req,ens=option
        parts=[(slots[v] if slots.get(v) in chosen else v) for v in req]
        def shorten(seq):
            return sorted(seq,key=lambda x:(-overlap(words(x)),len(x)))
        line=head
        if parts:
            line+=" requires "+", ".join(parts) if sum(map(len,parts))<300 else " requires (excerpt) "+shorten(parts)[0]
        if ens:
            line+=" ensures "+", ".join(ens) if sum(map(len,ens))<350 else " ensures (excerpt) "+shorten(ens)[0]
        return line
    # Budget helper declarations and definitions together; complete clauses stay intact.
    for opt in options:
        admit("available",display(opt),1300)
    ranked_defs=sorted(definitions,key=lambda k:(-seeds.get(k,0)*weight(k),k))
    for key in ranked_defs:
        if not seeds.get(key):
            break
        for name,body in definitions[key]:
            admit("available",name+" = "+body,1300)
    for line in original:
        admit("available",line,1300)
    result=guide+"\n"+json.dumps(card,ensure_ascii=False)
    return result if len(result)<=7200 else prompt
