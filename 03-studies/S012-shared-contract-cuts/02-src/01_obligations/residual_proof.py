"""A shared local proof state for program closure and model-proposed proof rules."""
from dataclasses import dataclass
from itertools import islice, product
import re

import contract_view as view
import finite_guard_join as finite
import premise_join as join

j,local=join.j,join.local


@dataclass(frozen=True)
class State:
    goal: str
    guards: tuple=()
    bind: tuple=()

    def wrap(self,body):
        return join.partial.Scope(self.goal,self.guards,self.bind).wrap(body)

    def guarded(self,condition):
        return State(self.goal,(*self.guards,condition),self.bind)

    def with_goal(self,goal):
        return State(goal,self.guards,self.bind)


def roots(target):
    return list(dict.fromkeys(State(s.goal,s.guards,s.bind) for s,_,_ in join.partial.scopes(target)))


def claim(goal,body=""):
    return "assert({ "+goal+" })"+(" by {\n"+body+"\n}" if body.strip() else ";")


@dataclass(frozen=True)
class Proof:
    code: str=""
    # The identical model structure with all program-synthesized local statements removed.
    empty_holes: str=""
    measure: str=""
    model: bool=False
    # At a composed root, independent program siblings survive removal of a model edge.
    origins: tuple=()

def merge_measure(*proofs):
    metrics={v.measure for v in proofs if v.measure}
    return next(iter(metrics),"") if len(metrics)<=1 else None


def bridge(cut,first,second):
    measure=merge_measure(first,second)
    if measure is None:
        return None
    return Proof(claim(cut,first.code)+"\n"+second.code,claim(cut,first.empty_holes)+"\n"+second.empty_holes,
                 measure,True,("cut",*first.origins,*second.origins))


def split(condition,first,second):
    measure=merge_measure(first,second)
    if measure is None:
        return None
    def wrap(a,b):
        return "if { "+condition+" } {\n"+a+"\n} else {\n"+b+"\n}"
    return Proof(wrap(first.code,second.code),wrap(first.empty_holes,second.empty_holes),measure,True,
                 ("case",*first.origins,*second.origins))


def boolean(text):
    if not text or len(text)>2400 or local.TRUST.search(text):
        return None
    return text if j.parse_formula(text) is not None else None


def decode(answer):
    sections=local.sections(answer)
    if not sections:
        sections=local.sections(view.sketch.normalize(answer))
    if not sections and answer.strip().startswith(("assert","if ","let ","reveal","broadcast","match ")):
        sections={"rust":answer.strip()}
    result={}
    for k in ("case","cut","measure"):
        v=sections.get(k,"").removeprefix("decreases " if k=="measure" else "").strip().rstrip(",;")
        if v and (expr:=boolean(v)):
            result[k]=expr
    for k in ("derive","use","then","else","rust","helper"):
        v=sections.get(k,sections.get("verus","") if k=="rust" else "")
        if v and (clean:=local.clean_stmts(v)):
            result[k]=clean
    if "read" in sections:
        result["read"]=sections["read"][:500]
    return result


def diagnostic(verdict):
    text=verdict.get("diagnostic","")
    errors=list(re.finditer(r"(?m)^error(?:\[.*?\])?:",text))
    if not errors:
        return "Verifier timed out." if verdict.get("timeout") else ""
    return text[errors[0].start():][:700].split("\n\nerror: aborting")[0]


def cuts_in_code(code):
    """Treat ordinary top-level assertions as proposed rule interfaces as well."""
    source=("verus! { proof fn sketch(){\n"+code+"\n} }").encode()
    root=j.p.rep.syntax().parse(source).root_node
    fn=next((n for n in j.p.rep.walk(root) if n.type=="function_item"),None)
    if fn is None:
        return []
    region=j.p.arg(fn,"body")
    if region is None:
        return []
    result=[]
    for stmt in region.named_children:
        expr=stmt.named_children[0] if stmt.type=="expression_statement" and stmt.named_children else stmt
        if expr.type not in ("assert_expression","assert_by_block_expression") or not expr.named_children:
            continue
        arg=expr.named_children[0].text.decode()
        left=source[region.start_byte+1:stmt.start_byte].decode()
        block=next((n for n in expr.named_children if n.type=="block"),None)
        if block is not None:
            left+="\n"+block.text[1:-1].decode()
        right=source[stmt.end_byte:region.end_byte-1].decode()
        if boolean(arg):
            result.append(dict(cut=arg,derive=left,use=right))
    return result[:2]


class Evidence:
    def __init__(self,cat,target):
        self.target=target
        self.cat=j.visible_transport.Catalog(cat)
        self.givens=tuple(j.fs.text(n) for n in join.atoms(j.clauses(target,"requires")))
        sites=view.sketch.sites(cat,target)
        entries=list(dict.fromkeys(e for s in sites for e in view.entries(cat,target,s)))
        self.index=view.Index(entries)
        self.names=list(dict.fromkeys(e.path for e in entries if "proof fn " in e.text))
        self.rules=j.Index(self.cat,target)
        self.owner=sites[0].owner if sites else target.name
        self.facts=join.positive_facts(self.cat,target,self.givens)

    def touches(self,state):
        env={**self.target.params,**dict(state.bind)}
        facts=[*state.guards,*self.givens]
        actions=self.rules.match(state.goal,facts,env)
        return list(dict.fromkeys(a.call for a in actions))[:4]

    def tactics(self,state):
        yield "smt",""
        calls=self.touches(state)
        for c in calls[:2]:
            yield "contract",c
        if len(calls)>1:
            yield "contract_join","\n".join(calls)
        goal=state.goal
        if any(x in goal for x in ("&","|","<<",">>","/","%","*","+","-")):
            vocab=local.words(goal)
            facts=[x for x in (*state.guards,*self.givens) if local.words(x) & vocab]
            for solver in ("bit_vector","nonlinear_arith"):
                for conditions in dict.fromkeys((tuple(facts[:5]),())):
                    yield solver,finite.prove(finite.implication(conditions,goal),solver)
        entries=self.index.select(goal,4,2400)
        reveals=[e.path for e in entries if "opaque" in e.text and e.name in local.words(goal)]
        if reveals:
            yield "reveal","\n".join("reveal("+p+");" for p in reveals)

    def program_splits(self,state):
        # Every guard is obtained from a conditional in a reachable specification.
        entries=self.index.select(state.goal,5,4500)
        scope={**self.target.params,**dict(state.bind)}
        query=j.parse_formula(state.goal)
        if query is None:
            return []
        pending=[(query,{})]
        calls=[n for n in j.p.rep.walk(query) if n.type=="call_expression"]
        for e in entries:
            if e.name not in local.words(state.goal):
                continue
            for d in self.cat.byname.get(e.name,()):
                if d.library or d.mode!="spec":
                    continue
                body=j.p.arg(d.node,"body")
                if body is None or len(body.text)>=2500:
                    continue
                for call in calls:
                    head=j.p.arg(call,"function")
                    args=j.p.arg(call,"arguments")
                    if head is None or args is None:
                        continue
                    name=j.fs.text(head).split("::")[-1]
                    values=[j.fs.text(n) for n in args.named_children]
                    if head.type=="field_expression":
                        name=j.fs.text(j.p.arg(head,"field"))
                        values.insert(0,j.fs.text(j.p.arg(head,"value")))
                    if name==d.name and len(values)==len(d.params) and all(len(v)<300 for v in values):
                        pending.append((body,dict(zip(d.params,values))))
        results=[]
        for root,mapping in pending:
            for n in j.p.rep.walk(root):
                if n.type=="if_expression":
                    cond=j.p.arg(n,"condition")
                    if cond is not None:
                        expr=j.fs.replace(cond,mapping) if mapping else j.fs.text(cond)
                        if len(expr)<200 and (local.words(expr)&scope.keys()) and expr not in results:
                            results.append(expr)
        return results[:3]

    def card(self,state,read="",feedback=""):
        env={**self.target.params,**dict(state.bind)}
        focus=state.goal+" "+" ".join(state.guards)
        words=local.words(focus)
        items=sorted(dict.fromkeys([*self.givens,*(f.text for f in self.facts)]),
                     key=lambda x:(-len(words&local.words(x)),len(x)))
        givens=[]
        for x in items:
            if x not in state.guards and sum(map(len,givens))+len(x)<1450:
                givens.append(x)
            if len(givens)>=7:
                break
        entries=self.index.select(read or focus,5 if read else 4,3000 if read else 2300)
        names=[n for n in self.names if n not in {e.path for e in entries}]
        return "\n".join(["Close this single Verus obligation. To add a missing proof rule, give an intermediate Boolean "
            "in a cut fence or a branch predicate in a case fence. The compiler searches the two resulting obligations. "
            "Optional derive/use or then/else fences give local ghost statements for a difficult side. "
            "A rust fence gives local statements; a measure fence sets decreases. A read fence requests a declaration.",
            "Caller "+self.owner[:700],"Variables "+", ".join(k+": "+v for k,v in env.items()),"Target "+state.goal,
            *("In this branch "+g for g in state.guards),*("Given "+g for g in givens),
            *(e.text for e in entries),*(["Other callable names "+", ".join(names[:14])[:700]] if names else []),
            *(["Local verifier observation: "+feedback] if feedback else [])])


def initial_templates(kernel,cat,target):
    old=kernel.old
    cuts=old.alg.find(cat,target)
    opaque=old.alg.static_bodies(cuts)
    path=old.observer.alg.find(cat,target)
    observers=old.observer.alg.bodies(path,old.observer.alg.static_templates(path)) if path else []
    frames=old.last.engine.frames(cat,target)
    parts=[old.last.engine.options(f,[],[],[])[0] for f in frames]
    combined=["\n".join(v) for v in islice(product(*parts),24)] if parts else []
    return list(dict.fromkeys(kernel.trial.interleave(opaque,observers,combined)))
