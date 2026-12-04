"""Join instantiated caller facts to scoped goals using shared syntax, then enumerate local proofs."""
from dataclasses import dataclass
from functools import lru_cache

import proof_sketch_join as sketch
import transition_slicing as slicing

proof=sketch.proof
p,fs=slicing.p,slicing.fs
MARK="Select a support for one local Verus obligation."
ORIGINAL_CANDIDATES=sketch.candidates


@lru_cache(maxsize=4096)
def features(expr):
    node=proof.j.parse_formula(expr)
    terms,heads,fields=set(),set(),set()
    if node is not None:
        for n in p.rep.walk(node):
            if n.type=="call_expression":
                app=slicing.project.guard.spec_application(n)
                if app:
                    heads.add(app[0])
            if n.type=="field_expression" and p.arg(n,"field") is not None:
                fields.add(fs.text(p.arg(n,"field")))
            if n.type in ("call_expression","field_expression","index_expression","binary_expression") and len(n.text)<=220:
                terms.add("".join(fs.text(n).split()))
    return frozenset(terms),frozenset(heads),frozenset(fields)


def identities(evidence,scope):
    # Only traverse terms in the current scope. A nested binder or pattern introduces new variables.
    goal=proof.j.parse_formula(scope.goal)
    todo=[goal] if goal is not None else []
    count=0
    while todo and count<24:
        node=todo.pop()
        if node.type in ("closure_expression","quantifier_expression","match_expression","block","if_expression"):
            continue
        todo.extend(reversed(node.named_children))
        if node.type!="call_expression":
            continue
        count+=1
        hit=slicing.decl_for(evidence.cat,evidence.target,node)
        if not hit:
            continue
        decl,args=hit
        rhs=slicing.project.spec.simple(decl)
        if rhs is None or len(rhs.text)>480 or any(x.type in ("let_declaration","match_expression","macro_invocation")
                                                   for x in p.rep.walk(rhs)):
            continue
        try:
            value=fs.replace(rhs,dict(zip(decl.params,map(fs.text,args))))
        except ValueError:
            continue
        expr="("+fs.text(node)+") == ("+value+")"
        if len(expr)<=440 and proof.boolean(expr):
            yield expr


@dataclass(frozen=True)
class Choice:
    scope: object
    facts: tuple

    def body(self,step):
        prefix="\n".join(proof.claim(f) for f in self.facts)
        return self.scope.wrap(prefix+"\n"+proof.claim(self.scope.goal,step))


def choices(evidence):
    all_facts=tuple(dict.fromkeys(f.text for f in evidence.facts if len(f.text)<=440))
    direct=set(evidence.givens)
    rows=[]
    for scope in proof.join.goal_scopes(evidence.cat,evidence.target):
        if len(scope.goal)>510 or sum(map(len,scope.guards))>430:
            continue
        goal_key="".join(scope.goal.split())
        gt,gh,gf=features(scope.goal)
        ranked=[]
        definitions=list(identities(evidence,scope))[:5]
        for fact in dict.fromkeys([*all_facts,*definitions]):
            if "".join(fact.split())==goal_key or fact in scope.guards:
                continue
            ft,fh,ff=features(fact)
            terms,heads,fields=ft & gt,fh & gh,ff & gf
            if not (terms or heads or fields):
                continue
            score=(bool(terms),len(terms),len(heads),len(fields),fact not in direct,-len(fact))
            ranked.append((score,fact))
        ranked.sort(reverse=True)
        for score,fact in ranked[:2]:
            # Allow one supporting dependency that links into this fact through a concrete subterm.
            companions=[other for _,other in ranked if other!=fact and
                        (features(other)[0]&features(fact)[0])-gt and len(fact)+len(other)<=580]
            facts=(*companions[:1],fact)
            rows.append((score,Choice(scope,facts)))
    rows.sort(key=lambda item:item[0],reverse=True)
    ranked=list(dict.fromkeys(c for _,c in rows))
    first={}
    for option in ranked:
        first.setdefault(option.scope,option)
    return list(dict.fromkeys([*first.values(),*ranked]))[:3]


class DependencyBook(sketch.Book):
    def __init__(self):
        super().__init__()
        self.options=None
        self.offered=False
        self.current={}
        self.pocket=None

    def prepare(self,evidence):
        if self.options is None:
            self.options=choices(evidence)
        return self.options

    def cards(self,raw,target,evidence,read="",previous="",observation=""):
        self.current={}
        if self.offered or read or previous or not self.prepare(evidence):
            return super().cards(raw,target,evidence,read,previous,observation)
        self.offered=True
        self.current={"J"+str(i):c for i,c in enumerate(self.options,1)}
        parts=[MARK,"Caller variables "+", ".join(k+": "+v for k,v in target.params.items())]
        for label,c in self.current.items():
            parts.append(label)
            if c.scope.bind:
                parts.append("Local variables "+", ".join(k+": "+v for k,v in c.scope.bind))
            if c.scope.guards:
                parts.append("Under "+" && ".join("("+s+")" for s in c.scope.guards))
            parts.extend("Support "+f for f in c.facts)
            parts.append("Prove "+c.scope.goal)
        focus=" ".join(c.scope.goal+" "+" ".join(c.facts) for c in self.options)
        headers=[e.text for e in evidence.index.select(focus,8,2400) if "proof fn " in e.text and len(e.text)<=550]
        parts.extend(headers[:2])
        parts.append("Give the chosen ID in a cut fence. Optionally put a local ghost step in a derive fence. "
                     "The compiler asserts the support, restores the guards and binders, and enumerates visible lemma "
                     "calls at the remaining hole. To request a declaration, use a read fence.")
        if sum(map(len,parts))>3700:
            self.current={}
            return super().cards(raw,target,evidence,read,previous,observation)
        return "\n".join(parts)

    def add(self,data,key):
        token=data.get("cut","").strip()
        choice=self.current.get(token)
        self.pocket=None
        if choice is None:
            if token.startswith("J") and token[1:].isdigit():
                data={k:v for k,v in data.items() if k not in ("cut","derive","use")}
            super().add(data,key)
            return
        self.selected(key,token,choice)
        step=data.get("derive") or sketch.HOLE
        self.relations.append(choice.scope.goal)
        mapped={k:v for k,v in data.items() if k not in ("cut","derive")}
        if step==sketch.HOLE:
            self.pocket=(choice,key)
        mapped["plan"]=choice.body(step)
        if data.get("use"):
            mapped["plan"]+="\n"+data["use"]
        super().add(mapped,key)
        return mapped

    def selected(self,key,token,choice):
        pass


def candidates(book,evidence,state,program=False):
    if program and isinstance(book,DependencyBook):
        for choice in book.prepare(evidence)[:2]:
            body=choice.body("")
            yield sketch.Candidate(body,body,"",(),())
    if not program and isinstance(book,DependencyBook) and book.pocket:
        choice,key=book.pocket
        scope=choice.scope
        env={**evidence.target.params,**dict(scope.bind)}
        calls=evidence.rules.match(scope.goal,[*scope.guards,*choice.facts,*evidence.givens],env)
        # Only the program chooses concrete calls. Bind proof variables inside their original scope.
        for step in ["",*dict.fromkeys(a.call for a in calls)][:5]:
            yield sketch.Candidate(choice.body(step),choice.body(""),"",(key,),(step,) if step else ())
    yield from ORIGINAL_CANDIDATES(book,evidence,state,program)
