"""Join two repository contracts and expose one scoped, unsatisfied obligation."""
from dataclasses import dataclass
from functools import lru_cache
import json
import re

import captured_predicates as captured
from contract_evidence import a, flat, words
from contract_residual import tokens

engine = captured.join
j, fs, p = captured.j, captured.fs, captured.p
MARK = "/*__local_successor_proof__*/"


@lru_cache(maxsize=4096)
def formula(raw):
    return j.parse_formula(raw)


def short(node):
    return " ".join(fs.text(node).split())


def beta(raw):
    """Reduce concrete unary closure applications, including closures received as actual arguments."""
    for _ in range(8):
        root = formula(raw)
        if root is None:
            break
        for n in p.rep.walk(root):
            if n.type != "call_expression":
                continue
            fn = p.unwrap(p.arg(n, "function"))
            if fn.type != "closure_expression":
                continue
            variables = j.sr.parameters(p.arg(fn, "parameters"))
            args = p.call(n)[1]
            if len(args) == len(variables):
                value = fs.replace(p.arg(fn, "body"), dict(zip(variables, map(fs.text, args))))
                raw = engine.replace_node(root, n, value)
                break
        else:
            break
    return raw


class Entry:
    """Index single-premise rules with an actual entry fact; infer remaining arguments from the desired effect."""
    def __init__(self, search, rules):
        self.search = search
        nodes = j.clauses(search.target, "requires")
        self.facts = {tokens(n): short(n) for n in nodes}
        self.rules = {}
        self.cache = {}
        for decl in rules:
            pre = j.clauses(decl, "requires")
            if len(pre) != 1 or decl.result:
                continue
            for fact in nodes:
                env = {}
                if not engine.syntax.aligned(pre[0], fact, decl.params, env):
                    continue
                for post in j.clauses(decl, "ensures"):
                    actual = formula(beta(fs.replace(post, env)))
                    if actual is not None:
                        self.rules.setdefault(j.form(actual)[0], []).append((decl,env,actual))

    def support(self, fact):
        if fact not in self.cache:
            n = formula(fact)
            value = None
            if n is not None and tokens(n) in self.facts:
                value = ""
            elif n is not None:
                for decl, fixed, pattern in self.rules.get(j.form(n)[0], ()):
                    env = dict(fixed)
                    if engine.syntax.aligned(pattern, n, decl.params.keys()-fixed.keys(), env) and decl.params.keys()<=env.keys():
                        value = engine.invocation(self.search, decl, env)
                        break
            self.cache[fact] = value
        return self.cache[fact]

    def discharge(self, facts):
        steps, missing = [], []
        for fact in facts:
            step = self.support(fact)
            if step is None:
                missing.append(fact)
            elif step and step not in steps:
                steps.append(step)
        return steps, missing


@dataclass(frozen=True)
class Plan:
    producer: str
    consumer: str
    code: str
    need: str
    residuals: tuple
    local: tuple
    connection: str
    automatic_calls: int
    rank: tuple


def declaration_map(s):
    return {d.key:d for d in s.cat.rules if not d.library and d.key!=s.target.key
            and s.cat.call_owner(d,s.target)}


def projection(edge):
    if not edge.abstracted or not edge.predicate:
        return None
    n = p.unwrap(formula(edge.predicate))
    if n.type!="closure_expression":
        return None
    params = j.sr.parameters(p.arg(n,"parameters"))
    if len(params)!=1:
        return None
    var,typ = next(iter(params.items()))
    if not typ or typ==edge.binder_type:
        return None
    env = {}
    if engine.syntax.aligned(p.arg(n,"body"),formula(edge.relation),params,env) and var in env and edge.binder in words(env[var]):
        return typ,env[var]
    return typ,None


def form_plan(edge,decls,entry):
    source,consumer = decls[edge.producer],decls[edge.consumer]
    before = dict(zip(source.params,edge.source_args,strict=True))
    after = dict(zip(consumer.params,edge.consumer_args,strict=True))
    call = engine.invocation(entry.search,source,before)
    invoke = engine.invocation(entry.search,consumer,after)
    setup, missing = entry.discharge([fs.replace(n,before) for n in j.clauses(source,"requires")])
    rest = [fs.replace(n,after) for n in j.clauses(consumer,"requires") if fs.text(n)!=edge.premise]
    finish, outstanding = entry.discharge(rest)
    slots = tuple(missing+outstanding)
    code = edge.body
    notes = []
    orientation = "direct" if not edge.abstracted else "universal"
    image = projection(edge)
    if image:
        typ,expr = image
        if not expr or edge.without_transport:
            return
        # The target quantifies over a different type. A value in the producer's domain
        # proves the image case; the complement needs its own proof in the target scope.
        var = "successor_arg"
        reserved = j.sr.words(entry.search.original)
        while var in reserved:
            var += "_"
        quantified = next((n for n in j.clauses(consumer,"requires") if fs.text(n)==edge.premise),None)
        formal, = j.sr.parameters(p.unwrap(quantified).named_children[0])
        conclusion = fs.replace(p.arg(p.unwrap(quantified),"body"),dict(after,**{formal:var}))
        typed = edge.binder+": "+edge.binder_type
        condition = expr+" == "+var
        body = ["let "+edge.alias+" = "+edge.predicate+";",
                "assert forall |"+var+": "+typ+"| "+conclusion+" by {",
                "if exists |"+typed+"| "+condition+" {",
                "let "+edge.binder+" = choose |"+typed+"| "+condition+";",*setup,call,
                "} else {",MARK,"}","}",*finish,invoke]
        need = beta(conclusion.replace(edge.alias+"(", "("+edge.predicate+")("))
        notes = [var+": "+typ, "no witness: !(exists |"+typed+"| "+condition+")"]
        slots = (*slots,need)
        code = "\n".join(body)
        orientation = "image"
    else:
        if edge.abstracted and missing:
            notes.append(edge.binder+": "+edge.binder_type)
        elif not edge.abstracted and not missing:
            notes.extend(fs.replace(n,before) for n in j.clauses(source,"ensures"))
        # Insert each group inside its own lexical scope, next to the actual call.
        prefix = [*setup, *([MARK] if missing else []), call]
        suffix = [*finish, *([MARK] if not missing and outstanding else []), invoke]
        code = code.replace(call,"\n".join(prefix),1)
        at = code.rfind(invoke)
        if at<0:
            return
        code = code[:at]+"\n".join(suffix)+code[at+len(invoke):]
        need = next(iter(slots),edge.goal)
        if MARK not in code:
            code += "\n"+MARK
    rank = (edge.score[0],not slots, bool(edge.without_transport),orientation=="image",
            -len(slots),len(setup)+len(finish),*edge.score[1:])
    return Plan(source.key,consumer.key,code,need,slots,tuple(notes),orientation,len(setup)+len(finish),rank)


def search(view):
    target = view.target
    body = a.arg(target.node,"body")
    if target.mode!="proof" or target.result or any(n.type not in ("line_comment","block_comment") for n in body.named_children):
        return []
    decls = declaration_map(view)
    if len(decls)<2:
        return []
    edges = engine.build(view,captured.bridges,linked=True)
    if not edges:
        return []
    entry = Entry(view,decls.values())
    found = {}
    for edge in edges:
        if edge.producer not in decls or edge.consumer not in decls:
            continue
        try:
            plan = form_plan(edge,decls,entry)
        except ValueError:
            # Capture-avoiding substitution cannot instantiate this edge.
            continue
        if plan and (plan.code not in found or found[plan.code].rank<plan.rank):
            found[plan.code]=plan
    return sorted(found.values(),key=lambda t:t.rank,reverse=True)


def render(view,plan,fragment=""):
    if fragment and (not a.logic.clean_stmts(fragment) or re.search(
        r"\b(?:proof_from_false|uninterp|axiom|fn|ensures|requires|unsafe|decreases_when)\b|#\s*!?\[\s*(?:cfg|verifier)|\b(?:include|include_bytes|include_str)!",
        fragment)):
        return None
    body = a.arg(view.target.node,"body")
    new = "{\n"+plan.code.replace(MARK,fragment)+"\n}"
    return (view.raw[:body.start_byte]+new.encode()+view.raw[body.end_byte:]).decode()


def question(view,plan):
    if len(plan.need)>1800:
        return ""
    symbols = words(plan.need+" "+" ".join(plan.local))
    card = dict(goal=plan.need,scope=view.target.params,local=plan.local)
    facts = [flat(n) for n in j.clauses(view.target,"requires")]
    def select(values,cap):
        result=[]
        for v in sorted(values,key=lambda s:(-len(symbols & words(s))/max(1,len(words(s)))**.5,len(s),s)):
            if len(result)<5 and sum(map(len,result))+len(v)<=cap and v not in result:
                result.append(v)
        return result
    card["entry"]=select(facts,800)
    # Pass complete helper interfaces. A model may use these helpers in a local fragment.
    bank=[]
    for d in declaration_map(view).values():
        req=[flat(n) for n in j.clauses(d,"requires")]
        post=[flat(n) for n in j.clauses(d,"ensures")]
        if d.key not in (plan.producer,plan.consumer) and post and any(words(t)&symbols for t in post):
            bank.append(d.key+"("+", ".join(k+": "+v for k,v in d.params.items())+") requires "+
                        " && ".join(req)+" ensures "+" && ".join(post))
    card["helpers"]=select(bank,1250)
    return ('Complete only the indicated Verus proof obligation at its local scope. Return JSON '
            '{"fragments":["proof statements"]} with up to two alternatives. The two outer lemma calls '
            'are already generated. Use available contracts for helper calls.\n'+json.dumps(card,ensure_ascii=False))


def fragments(raw):
    try:
        obj=json.loads(re.sub(r"^`{3}(?:json)?\s*|\s*`{3}$","",raw.strip()))
        seq=obj.get("fragments") if isinstance(obj,dict) else None
        if isinstance(seq,list):
            return [s for s in seq[:2] if isinstance(s,str) and 0<len(s)<=2500]
    except ValueError:
        pass
    return []
