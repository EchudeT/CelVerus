"""Rank proof contracts by directed paths between a lexical goal and its evidence."""
from collections import Counter, defaultdict
from dataclasses import dataclass
from math import log1p
import re

import lexical_proof_holes as lexical


engine=lexical.e
j=lexical.join.j
p=j.p


def words(text):
    return set(re.findall(r"\b[A-Za-z_]\w*\b",text))


def symbols(text):
    # Keep operations, nominal types, value projections and constants; omit local variable spellings.
    calls=re.findall(r"\b([A-Za-z_]\w*)\s*(?=\(|::<|!)",text)
    fields=re.findall(r"\.\s*([A-Za-z_]\w*)",text)
    types=re.findall(r"\b[A-Z][A-Za-z_0-9]*\b",text)
    result=set(calls+fields+types)-{"if","while","assert","forall","exists","trigger","by","old","reveal","Some","Self"}
    if "@" in text:
        result.add("view")
    if "[" in text:
        result.add("index")
    return result


@dataclass(frozen=True)
class Contract:
    name: str
    label: str
    text: str
    post: frozenset
    pre: frozenset
    proof: bool


class Relations:
    def __init__(self, search):
        ev=search.evidence
        self.other={}
        self.spec=defaultdict(list)
        self.rules=[]
        visible={(v.name,v.path):v for v in ev.index.pool}
        for entry in visible.values():
            if "spec fn " not in entry.text and "proof fn " not in entry.text:
                self.other[entry.name]=entry.text
        for decl in search.cat.decls:
            if decl.library or decl is search.target or decl.mode not in ("spec","proof"):
                continue
            path=ev.cat.call_owner(decl,search.target)
            paths=[key[1] for key in visible if key[0]==decl.name]
            if not path and "self" in decl.params and (decl.public or decl.module==search.target.module):
                path=decl.owner+"::"+decl.name
            if not path and not paths:
                continue
            label=path or paths[0]
            text=engine.view.native.source_entry(decl,label)
            pre=symbols(" ".join(n.text.decode() for n in p.clause(decl.node,"requires")))
            post=symbols(" ".join(n.text.decode() for n in p.clause(decl.node,"ensures")))
            entry=Contract(decl.name,label,text,frozenset(post),frozenset(pre),decl.mode=="proof")
            if entry.proof:
                self.rules.append(entry)
            else:
                self.spec[decl.name].append(entry)
        for entry in visible.values():
            if "proof fn " in entry.text and not any(r.name==entry.name for r in self.rules):
                pre,sep,post=entry.text.partition(" ensures ")
                self.rules.append(Contract(entry.name,entry.path,entry.text,frozenset(symbols(post)),
                                           frozenset(symbols(pre)),True))
        freq=Counter(k for rule in self.rules for k in rule.pre|rule.post)
        self.idf={k:log1p((len(self.rules)+1)/(1+v)) for k,v in freq.items()}

    def reach(self,expression):
        levels={name:1.0 for name in symbols(expression)}
        front=dict(levels)
        for _ in range(3):
            nxt={}
            for name,weight in front.items():
                bodies=[d.text for d in self.spec.get(name,())]
                if name in self.other:
                    bodies.append(self.other[name])
                for body in bodies:
                    for dep in symbols(body)-levels.keys():
                        nxt[dep]=max(nxt.get(dep,0),weight*.45)
            levels.update(nxt)
            front=nxt
        return levels

    def slice(self,goal,facts,sketch,read):
        focus=self.reach(goal)
        given=self.reach(facts)
        local=self.reach(sketch)
        requested=words(read)
        def overlap(items,side):
            return sum(self.idf.get(k,1.)*side.get(k,0) for k in sorted(items))
        def rank(rule):
            right=overlap(rule.post,focus)+.85*overlap(rule.post,local)
            left=overlap(rule.pre,given)+.5*overlap(rule.pre,local)
            return right+.8*min(left,right)+.3*left+25*(rule.name in requested)
        first=sorted(self.rules,key=lambda r:(-rank(r),r.label))
        # A first link creates antecedents; a second lemma may supply one of them.
        needed={v:1. for r in first[:3] for v in r.pre}
        chain=sorted(self.rules,key=lambda r:(-(overlap(r.post,needed)+.25*rank(r)),r.label))
        rules=list(dict.fromkeys([*first[:3],*chain[:2],*first[3:6]]))
        defs=[(name,e.text) for name,entries in self.spec.items() for e in entries]+list(self.other.items())
        defs.sort(key=lambda item:(-(30*(item[0] in requested)+4*focus.get(item[0],0)
                   +3*local.get(item[0],0)+2*given.get(item[0],0)+.5*(item[0] in needed)),len(item[1]),item[0]))
        def pack(items,limit):
            out=[]
            for name,body in items:
                remaining=limit-sum(map(len,out))
                if remaining<130:
                    break
                if len(body)>min(remaining,2100):
                    if remaining<550:
                        continue
                    body=body[:min(remaining-8,2050)]+" [...]"
                out.append(body)
            return out
        return pack([(r.name,r.text) for r in rules],3300),pack(defs,5400)


@dataclass(frozen=True)
class Plan:
    body: str
    measure: str=""
    helper: str=""


def patches(plan,target,raw):
    """Insert proof-only siblings in the original source and change the designated proof body."""
    if engine.local.TRUST.search(plan.body+" "+plan.helper+" "+plan.measure):
        return None
    clean=engine.local.clean_stmts(plan.body)
    if clean is None or plan.measure and not engine.boolean(plan.measure):
        return None
    src=engine.local.patch(raw,target,clean,plan.measure)
    if not src or not plan.helper:
        return src
    helper=plan.helper.strip()
    wrapper=("verus! {\n"+helper+"\n}").encode()
    root=lexical.tree(wrapper)
    funcs=[n for n in p.rep.walk(root) if n.type=="function_item"]
    # Accept exactly one checked proof declaration; exclude attached attributes and other items.
    if len(funcs)!=1 or funcs[0].text!=helper.encode() or not re.match(r"(?:pub\s+)?proof\s+fn\s+\w+",helper):
        return None
    if p.arg(funcs[0],"body") is None or p.arg(funcs[0],"name").text.decode()==target.name:
        return None
    node=target.node
    while node.parent and node.parent.type=="declaration_with_attrs":
        node=node.parent
    data=src.encode()
    return (data[:node.start_byte]+helper.encode()+b"\n"+data[node.start_byte:]).decode()


def edits(answer,previous,target):
    parts=engine.local.sections(answer)
    parsed=lexical.edits(answer,target)
    body=next((parsed[k] for k in ("plan","rust","step") if parsed.get(k)),"")
    helper=parts.get("helper",previous.helper)
    measure=parsed.get("measure",previous.measure)
    plans=[]
    if body:
        plans.append(Plan(body,measure,helper))
    if parsed.get("step") and lexical.HOLE in previous.body:
        for index in range(min(previous.body.count(lexical.HOLE),4)):
            plans.insert(0,Plan(lexical.join.replace_at(previous.body,index,parsed["step"]),measure,helper))
    if not body and (helper!=previous.helper or measure!=previous.measure):
        plans.append(Plan(previous.body,measure,helper))
    if previous.body and parts.get("old") and parts.get("new") and previous.body.count(parts["old"])==1:
        plans.insert(0,Plan(previous.body.replace(parts["old"],parts["new"],1),measure,helper))
    return plans,parts.get("read","")


def localize(candidate,plan,errors,target):
    """Open just the assertion reported by Verus; keep its binders and path for the next reply."""
    if not errors or lexical.HOLE in plan.body:
        return None
    raw=candidate.encode()
    lines=raw.splitlines(keepends=True)
    offsets=[0]
    for line in lines:
        offsets.append(offsets[-1]+len(line))
    source_tree=lexical.tree(raw)
    fn=next((n for n in p.rep.walk(source_tree) if n.type=="function_item" and
             p.arg(n,"name") is not None and p.arg(n,"name").text.decode()==target.name and
             p.arg(n,"body") is not None and p.arg(n,"body").text[1:-1].decode().strip()==plan.body.strip()),None)
    if fn is None:
        return None
    block=p.arg(fn,"body")
    for err in errors:
        pos=re.search(r"--> [^\n]+?:(\d+):(\d+)",err)
        if pos is None or not 1<=int(pos[1])<=len(lines):
            continue
        cursor=offsets[int(pos[1])-1]+int(pos[2])-1
        nodes=[n for n in p.rep.walk(block) if n.type=="assert_expression" and n.start_byte<=cursor<n.end_byte]
        if not nodes:
            continue
        assertion=min(nodes,key=lambda n:n.end_byte-n.start_byte)
        insertion=assertion.end_byte
        body=(raw[block.start_byte+1:insertion]+(" by { "+lexical.HOLE+" }").encode()+
              raw[insertion:block.end_byte-1]).decode().strip()
        return Plan(body,plan.measure,plan.helper)
    return None
