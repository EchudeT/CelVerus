"""Select a witness source after exposing a positive existential in a repository contract."""
from dataclasses import dataclass
from itertools import islice, product
import json
import re

import partial_premise_application as syntax

fs, j = syntax.fs, syntax.j


def claim(expr):
    return "assert({ " + expr + " });"


def subst(expr, env):
    node = fs.node(expr)
    if node is None:
        # Keep compound blocks, in particular the conjunction under a quantifier.
        node = fs.parse_formula(expr)
    if node is None:
        raise ValueError("invalid witness expression")
    return fs.replace(node, env)


def declarations(bind):
    return ", ".join(k + (": " + t if t else "") for k,t in bind.items())


@dataclass
class Goal:
    node: dict
    path: tuple
    scope: dict

    def wrap(self, code):
        for parent in reversed(self.path):
            if parent["kind"] == "forall":
                code = "assert forall |" + declarations(parent["bind"]) + "| " + parent["body"] + " by {\n" + code + "\n}"
            elif parent["kind"] == "implies":
                code = "if " + parent["guard"] + " {\n" + code + "\n}"
        return code


def goals(node, scope, path=()):
    k = node["kind"]
    if k == "exists" and len(node["bind"]) == 1 and all(node["bind"].values()):
        yield Goal(node, path, scope)
    elif k in ("forall","implies"):
        yield from goals(node["child"], {**scope, **node.get("bind", {})}, (*path,node))
    elif k == "and":
        for n in node["children"]:
            yield from goals(n,scope,path)


@dataclass(frozen=True)
class Fact:
    guards: tuple
    chain: tuple
    expr: str
    binder: str = ""
    typ: str = ""
    predicate: str = ""

    def guarded(self, body):
        if not self.guards:
            return body
        return "if " + " && ".join("("+g+")" for g in self.guards) + " {\n" + body + "\n}"


def instances(n, scope, env, guards=(), chain=()):
    k = n["kind"]
    if k == "forall":
        terms = [[v for v,sort in scope.items() if sort == t][:3] for t in n["bind"].values()]
        for args in islice(product(*terms), 6):
            local = {**env, **dict(zip(n["bind"],args))}
            yield from instances(n["child"], scope, local, guards, (*chain, subst(n["body"],local)))
    elif k == "implies":
        yield from instances(n["child"],scope,env,(*guards,subst(n["guard"],env)),chain)
    elif k == "and":
        for child in n["children"]:
            yield from instances(child,scope,env,guards,chain)
    elif k == "exists" and len(n["bind"]) == 1:
        name,typ = next(iter(n["bind"].items()))
        yield Fact(guards,chain,subst(n["expr"],env),name,typ,subst(n["body"],env))
    elif k == "atom":
        yield Fact(guards,chain,subst(n["expr"],env))


@dataclass(frozen=True)
class Option:
    setup: str
    value: str
    guard: str = ""


@dataclass
class Pocket:
    goal: Goal
    groups: dict
    support: str
    evidence: tuple

    def body(self, options, support):
        name,typ = next(iter(self.goal.node["bind"].items()))
        blocks = []
        for o in options:
            checked = claim(subst(self.goal.node["body"],{name:o.value}))
            code = "{\n" + o.setup + "\n" + checked + "\n" + claim(self.goal.node["expr"]) + "\n}"
            blocks.append(("if " + o.guard + " " if o.guard else "") + code)
        return self.goal.wrap("\n".join([self.support if support else "", *blocks]))

    def menu(self):
        name,typ = next(iter(self.goal.node["bind"].items()))
        lines = [f"Select one source of a {typ} value for {name}. Return only a JSON object with integer id.",
                 "Need " + self.goal.node["body"][:430]]
        guards = [p["guard"] for p in self.goal.path if p["kind"]=="implies"]
        lines += ["Given "+g[:190] for g in guards[-2:]]
        lines += ["Fact " + f[:185] for f in self.evidence[:2]]
        for i,(label,options) in enumerate(self.groups.items(),1):
            preview = options[0].setup or options[0].value
            lines.append(f"{i}. {label}: "+preview[:220])
        return "\n".join(lines)

    def candidates(self, label):
        opts = self.groups[label]
        # Together, guarded premise witnesses can cover distinct cases of one disjunction.
        batches = [opts] if len(opts)>1 and all(o.guard for o in opts) else []
        batches.extend([o] for o in opts)
        return dict.fromkeys(self.body(batch, support) for batch in batches for support in (True,False))


def pocket(search,goal,facts,req):
    name,typ = next(iter(goal.node["bind"].items()))
    words = j.sr.words(goal.node["body"]) - {name}
    ranked = sorted(dict.fromkeys(facts),key=lambda f:(-len(words & j.sr.words(f.expr)),len(f.guards),len(f.expr)))
    relevant = [f for f in ranked if words & j.sr.words(f.expr)]
    support = "\n".join(f.guarded("\n".join(claim(q) for q in dict.fromkeys((*f.chain,f.expr))))
                        for f in relevant[:3] if max(map(len,(*f.chain,f.expr,*f.guards)))<740)
    groups = {}
    choose = []
    for f in ranked:
        if f.typ == typ:
            setup = "let " + f.binder + ": " + typ + " = choose |" + f.binder + ": " + typ + "| " + f.predicate + ";"
            guard = " && ".join("("+q+")" for q in (*f.guards,f.expr))
            choose.append(Option(setup,f.binder,guard))
    if choose:
        groups["witness of a premise"] = list(dict.fromkeys(choose))[:4]
    locals_ = [Option("",v) for v,t in goal.scope.items() if t==typ]
    if locals_:
        groups["in-scope value"] = locals_[:6]
    if typ in ("int","nat","usize","u64","u32"):
        groups["numeric base value"] = [Option("","0"+typ),Option("","1"+typ)]
    bank = {**syntax.typed_terms(search,req), **goal.scope}
    observed = [Option("",v) for v,t in bank.items() if t==typ and v not in goal.scope]
    if observed:
        groups["typed term in a precondition"] = observed[:4]
    calls = []
    for d in search.cat.rules:
        if d is search.target or d.library or d.result!=typ or len(d.params)>5:
            continue
        path = search.cat.call_owner(d,search.target)
        if not path:
            continue
        choices = [[v for v,t in bank.items() if t==sort][:3] for sort in d.params.values()]
        opts = []
        for args in islice(product(*choices),4):
            call = j.ct.induction.branch.call_text(d.name if "self" in d.params else path,d.params,dict(zip(d.params,args)))
            opts.append(Option("let "+name+" = "+call,name))
        if opts:
            score = len(words & j.sr.words(" ".join(fs.text(n) for n in j.clauses(d,"ensures"))))
            calls.append((-score,path,opts))
    for _,path,opts in sorted(calls,key=lambda item:item[:2])[:2]:
        groups["return of "+path] = opts
    return Pocket(goal,groups,support,tuple(f.expr for f in relevant))


def analyze(search,focus_class=fs.Focus):
    req = j.clauses(search.target,"requires")
    focus = focus_class(search.cat,search.target)
    focus.used.update(j.sr.words(search.target.node.text.decode()))
    found = []
    for n in j.clauses(search.target,"ensures"):
        found.extend(goals(focus.shape(fs.text(n)),search.target.params))
    if not found:
        return [],0
    # A fresh counter space per premise keeps goal binders distinct and avoids cross-clause fuel starvation.
    premise_shapes = []
    used = set(focus.used)
    for n in req:
        pf = focus_class(search.cat,search.target)
        pf.used.update(used)
        shape = pf.shape(fs.text(n))
        used.update(pf.used)
        premise_shapes.append(shape)
    pockets = []
    for goal in found[:3]:
        facts = [f for n in premise_shapes for f in islice(instances(n,goal.scope,{}),20)]
        pk = pocket(search,goal,facts,req)
        if pk.groups:
            pockets.append(pk)
    return pockets,len(found)


def selected(reply,labels):
    try:
        n = json.loads(re.sub(r"^```(?:json)?\s*|\s*```$","",reply.strip()))["id"]
    except (ValueError,KeyError,TypeError):
        return None
    return labels[n-1] if type(n) is int and 1<=n<=len(labels) else None
