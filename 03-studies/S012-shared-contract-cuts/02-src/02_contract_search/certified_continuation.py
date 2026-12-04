"""Turn visible contract applications into verifier-certified sufficient continuations."""
from dataclasses import dataclass
from itertools import zip_longest

import relation_splice as join
import open_obligation as syntax


@dataclass(frozen=True)
class Continuation:
    calls: tuple
    needs: tuple

    @property
    def premise(self):
        return conjunction(self.needs)

    def finish(self, proof):
        return "\n".join((proof, *self.calls))


def conjunction(terms):
    return " && ".join("({ "+x+" })" for x in terms) or "true"


def enumerate_chains(catalog, target, out_of_time=lambda: False):
    visible = join.visible_transport.Catalog(catalog)
    index = join.Index(visible,target)
    givens = [join.fs.text(atom) for n in join.clauses(target,"requires")
              for atom in join.ct.induction.conjuncts(n)]
    known = {join.normalized(x) for x in givens}
    posts = [n.text.decode() for n in join.clauses(target,"ensures")]
    single, double = {}, {}
    matches = {}

    def matching(term):
        if term not in matches:
            matches[term] = index.match(term,givens,target.params)
        return matches[term]

    def residual(needs):
        return tuple(dict.fromkeys(n for n in needs if join.normalized(n) not in known))

    for post in posts:
        if out_of_time():
            break
        for last in matching(post):
            if out_of_time():
                break
            needs = residual(last.needs)
            end = Continuation((last.call,),needs)
            single.setdefault(end,None)
            for condition in needs:
                if out_of_time():
                    break
                if len(matches)>=32 and condition not in matches:
                    continue
                key=join.normalized(condition)
                for first in matching(condition):
                    if first.call==last.call or join.normalized(first.fact)!=key:
                        continue
                    rest=residual((*first.needs,*(n for n in needs if join.normalized(n)!=key)))
                    double.setdefault(Continuation((first.call,last.call),rest),None)
    return [v for pair in zip_longest(single,double) for v in pair if v is not None][:12]


def conditional(raw,target,plan,include_calls):
    """Check the implication in a scratch copy. The final source always keeps its original contracts."""
    clause=next(n for n in join.p.rep.walk(target.node) if n.type=="ensures_clause")
    region=join.p.arg(target.node,"body")
    goal=conjunction(n.text.decode() for n in join.clauses(target,"ensures"))
    cond=plan.premise
    post="ensures ("+cond+") ==> ("+goal+"),\n"
    proof="\n".join(plan.calls) if include_calls else ""
    body="{\nif "+cond+" {\n"+proof+"\n}\n}"
    return (raw[:clause.start_byte]+post.encode()+raw[clause.end_byte:region.start_byte]+
            body.encode()+raw[region.end_byte:]).decode()


def question(target,plan,available):
    givens=[n.text.decode() for n in join.clauses(target,"requires")]
    focus=syntax.words(" ".join([*givens,*plan.needs]))
    ranked=sorted(available,key=lambda e:(e.name not in focus,e.rank))
    declarations=[]
    used=0
    for e in ranked:
        if e.name in focus and e.text not in declarations and used+len(e.text)<=2700:
            declarations.append(e.text)
            used+=len(e.text)
    return "\n".join(["Establish this local premise in Verus. Return ghost statements in a rust fence. "
         "Optionally give an intermediate Boolean in a cut fence and its proof in a derive fence. "
         "The continuation is already supplied by the compiler.",
         "Variables: "+", ".join(k+": "+v for k,v in target.params.items()),
         *("Given: "+g for g in givens),"Premise: "+plan.premise,*declarations])


def completions(plan,reply):
    parts=syntax.sections(reply)
    proof=syntax.clean_stmts(parts.get("rust",parts.get("verus","")))
    cut=syntax.expression(parts.get("cut",""))
    derive=syntax.clean_stmts(parts.get("derive",""))
    fragments=[]
    if proof:
        fragments.append(proof)
    if cut and derive is not None:
        fragments.append("assert("+cut+") by {\n"+derive+"\n}\n"+(proof or ""))
    return list(dict.fromkeys(plan.finish(body) for f in fragments for body in
                ("assert("+plan.premise+") by {\n"+f+"\n}", f+"\nassert("+plan.premise+");")))
