"""A verifier-driven search over edits to one target and reads from its masked interface index."""
from collections import Counter
from dataclasses import dataclass
from itertools import product, islice
import json
import re

from shared_relation_search import a, interface
from contract_evidence import words


@dataclass
class Entry:
    name: str
    path: str
    content: str
    terms: set
    library: bool


def terms(s):
    names=words(s)
    return names | {p.lower() for n in names for p in re.findall(r"[A-Z]?[a-z]+|[A-Z]+(?![a-z])",n) if len(p)>2}


def compact(s):
    return "\n".join(line.strip() for line in s.splitlines() if line.strip() and not line.lstrip().startswith("//"))


class Interfaces:
    def __init__(self,view):
        self.rows=[]
        self.freq=Counter()
        self.view=view
        for d in view.cat.decls:
            if d is view.target or d.library and d.mode not in ("proof","spec"):
                continue
            b=a.arg(d.node,"body")
            src=d.node.text.decode()
            head=src[:len(d.node.text[:b.start_byte-d.node.start_byte].decode())] if b else src
            attrs=d.node.parent.text[:d.node.start_byte-d.node.parent.start_byte].decode() if d.node.parent and d.node.parent.type=="declaration_with_attrs" else ""
            if d.mode=="spec" and b and (d.module==view.target.module or "open" in head.split()) and "external_body" not in attrs:
                content=src
            else:
                content=head
            path=view.cat.call_owner(d,view.target) or d.key
            self.add(d.name,path,attrs+"\n"+content,d.library)
        root=view.target.node
        while root.parent:
            root=root.parent
        for n in a.walk(root):
            if n.type in ("struct_item","enum_item","const_item","type_item","broadcast_group"):
                name=a.arg(n,"name")
                if name is not None:
                    src=n.text.decode()
                    if n.parent.type=="declaration_with_attrs":
                        src=n.parent.text.decode()
                    if n.type=="const_item" and "external_body" in src:
                        src=src.partition("=")[0]+" [external]"
                    self.add(a.txt(name),a.txt(name),src,False)

    def add(self,name,path,content,library):
        text=compact(content)
        entry=Entry(name,path,text,terms(text),library)
        self.rows.append(entry)
        self.freq.update(entry.terms)

    def lookup(self,query,limit,n=9):
        focus=terms(query)
        exact=words(query)
        def score(e):
            overlap=e.terms & focus
            value=sum(1/(1+self.freq[t])**.45 for t in overlap)
            value+=sum(2/(1+self.freq[t])**.35 for t in terms(e.name)&focus)
            return (9*(e.name in exact)+value)/(1.5 if e.library else 1)
        ranked=sorted(self.rows,key=score,reverse=True)
        out=[]
        for e in ranked:
            if not score(e):
                break
            v=e.path+"\n"+e.content
            if v not in out and len(v)<=limit:
                out.append(v)
                limit-=len(v)
            if len(out)>=n:
                break
        return "\n\n".join(out)

    def catalog(self,query):
        focus=terms(query)
        rows=[e for e in self.rows if not e.library and "proof fn" in e.content]
        rows.sort(key=lambda e:-sum(1/(1+self.freq[t])**.4 for t in terms(e.name)&focus))
        return ", ".join(dict.fromkeys(e.name for e in rows))[:3000]


GUIDE="""Complete the current target under its unchanged contracts in Verus 2025.11. The program supplies the target scope, matching repository interfaces, and the native checker. You can ask for more interfaces by exact name or concept using a read fence (one query per line). Only declarations in this masked problem are available. Use existing proof contracts, especially for transitions or induction. Make the smallest needed proof edits. Retain executable behavior. No assumptions, trust annotations or proof_from_false. Supply a JSON object in an edits fence: {"edits":[{"old":"unique body substring","new":["replacement1","optional replacement2"]}]}. Bound the search by giving one or two alternatives per changed site. The program enumerates combinations. For coupled changes you may use a body fence containing the target body contents excluding the two outer braces. A measure fence optionally supplies the function decreases expression. For loops write invariants/decreases before their opening brace. Distinguish a type's spec functions from its executable methods. Use local ghost bindings outside a proof block when later statements need them. For a proof fn returning a value, end with that value. Do not change signatures or executable code. Return only the needed fenced sections."""


def edit_bodies(body, entries):
    """Enumerate up to six consistent placements against one immutable input body."""
    domains = []
    for edit in entries:
        old, values = edit["old"], edit["new"]
        if isinstance(values,str):
            values = [values]
        if not isinstance(old,str) or not old or not isinstance(values,list) or not values or not all(isinstance(v,str) for v in values):
            return
        spans = [m.span() for m in re.finditer(re.escape(old),body)]
        if not spans:
            return
        groups = [[span] for span in spans[:5]]
        if len(spans)>1:
            groups.insert(0,spans)
        domains.append([[(i,j,v) for i,j in group] for group in groups for v in values[:2]])
    emitted = set()
    for selection in islice(product(*domains),128):
        patches = sorted(p for group in selection for p in group)
        if any(left[1]>right[0] for left,right in zip(patches,patches[1:])):
            continue
        out = body
        for i,j,replacement in reversed(patches):
            out = out[:i]+replacement+out[j:]
        if out not in emitted:
            yield out
            emitted.add(out)
            if len(emitted)==6:
                return


class Task:
    def __init__(self,view):
        self.view=view
        self.index=Interfaces(view)
        self.decl=view.target
        body=a.arg(self.decl.node,"body")
        self.lo,self.hi=body.start_byte,body.end_byte
        self.initial=body.text[1:-1].decode()
        self.head=view.raw[self.decl.node.start_byte:self.lo].decode().strip()
        self.extra={r:interface(view,r) for r in ("requires","ensures") if not a.j.clauses(self.decl,r)}
        node=self.decl.node
        while node and node.type not in ("impl_item","trait_item"):
            node=node.parent
        self.owner=""
        if node and a.arg(node,"body"):
            self.owner=node.text[:a.arg(node,"body").start_byte-node.start_byte].decode().strip()
        self.base_query=self.head+" "+self.initial+" "+json.dumps(self.extra)
        self.start_evidence=self.index.lookup(self.base_query,7000)

    def prompt(self,body,measure,diagnostics,reads,history):
        return "\n\n".join([GUIDE, self.owner, self.head, "Inherited clauses "+json.dumps(self.extra),
                            "Current target body\n"+body,"Current decreases "+(measure or "(in signature or absent)"),
                            "Native obligations\n"+diagnostics,"Interfaces\n"+self.start_evidence,
                            "Related proof declarations (request their contracts if needed)\n"+self.index.catalog(self.base_query),
                            "Requested interfaces and diagnostic dependencies\n"+reads,"Prior search\n"+history])

    def parse(self,answer,body,current_measure):
        sec=a.logic.sections(answer)
        queries=sec.get("read","").strip().splitlines()[:5]
        measure=sec.get("measure",current_measure).strip()
        if measure and (not a.logic.expression(measure) or FORBIDDEN.search(measure)):
            return queries,[]
        choices=[]
        if "body" in sec:
            choices.append(sec["body"].strip())
        if "edits" in sec:
            try:
                entries=json.loads(sec["edits"])["edits"]
                if not isinstance(entries,list) or not 1<=len(entries)<=20:
                    raise ValueError
                choices.extend(edit_bodies(body,entries))
            except (ValueError,KeyError,TypeError):
                pass
        return queries,[(s,measure) for s in dict.fromkeys(choices) if len(s)<80000 and
                        not FORBIDDEN.search(s) and a.logic.clean_stmts(s) is not None]

    def source(self,body,measure):
        return a.logic.patch(self.view.raw,self.decl,body,measure)


FORBIDDEN=re.compile(r"\b(?:admit|assume|assume_specification|proof_from_false|external_body|unsafe|unimplemented|unreachable|panic|abort|axiom|uninterp|decreases_when|decreases_by|assume_termination|global|loop_isolation|rlimit|external|allow_in_spec)\b|#\s*!?\s*\[\s*(?:cfg|verifier)|\b(?:include|include_bytes|include_str|macro_rules)!")


def feedback(verdict):
    result=[]
    for problem in verdict["issues"][:7]:
        lines=[]
        for sp in problem["spans"]:
            snippets=[s["text"].strip() for s in sp.get("text",[]) if s["text"].strip()]
            if snippets:
                lines.append((sp.get("label") or "here")+": "+" ".join(snippets)[:420])
        result.append(problem["message"]+" | "+" | ".join(lines[:3]))
    if verdict["native"] and not verdict["accepted"]:
        result.append("Verus passed. Lynette rejected the executable edit. Preserve executable statements verbatim, change proof annotations and existing ghost placeholders only.")
    if verdict["timeout"]:
        result.append("Verifier timed out on the submitted proof.")
    return "\n".join(result)[:4600]
