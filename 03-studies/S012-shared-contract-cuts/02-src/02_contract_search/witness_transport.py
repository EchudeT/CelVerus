"""Transport a repository lemma's returned witness through a small typed substitution space."""
from dataclasses import dataclass
from itertools import islice, product
import json
import re

import call_premises as cp
import closed_obligation_compiler as compiler
import producer_join as origins
from relation_elaboration import prove

a, pre = cp.a, cp.pre
arg, txt = cp.arg, cp.txt


def tail(target):
    if target.mode != "proof" or not origins.result_name(target):
        return None
    block = arg(target.node, "body")
    stmts = [n for n in block.named_children if n.type not in a.SKIP] if block else []
    if not stmts:
        return None
    last = pre.unwrap_stmt(stmts[-1])
    if last.type == "return_expression":
        return next((n for n in last.named_children if n.type not in a.SKIP), None)
    if stmts[-1].text.rstrip().endswith(b";"):
        return None
    return last


def predicates(nodes):
    return {pre.call_parts(n)[0] for root in nodes for n in a.walk(root) if n.type=="call_expression"}


@dataclass
class Application:
    name: str
    args: dict
    call: str
    before: tuple
    after: tuple
    match: int


class Space:
    def __init__(self, search):
        self.s = search
        target = search.target
        self.site = tail(target)
        self.result = origins.result_name(target)
        self.goals = a.j.clauses(target, "ensures")
        self.facts = a.j.clauses(target, "requires")
        self.options = []
        if self.site is None or not self.goals:
            return
        self.witness = self.result
        while re.search(r"\b"+re.escape(self.witness)+r"\b",txt(arg(target.node,"body"))) or self.witness in target.params:
            self.witness += "_proof"
        types = pre.binding_closure.TermTypes(search.cat,target)
        scope = pre.scope_at(search,self.site)
        operators = {txt(n).lstrip()[0] for root in [*self.facts,*self.goals] for n in a.walk(root)
                     if n.type=="unary_expression" and txt(n).lstrip().startswith(("!","-"))}
        pool = {}
        for name,ty in scope.items():
            if ty:
                pool.setdefault(ty, []).append(name)
        # Actual subexpressions are preferable to inventing expressions with free symbols.
        for n in [v for root in [*self.facts,*self.goals] for v in a.walk(root)]:
            if n.type not in {"binary_expression","unary_expression","type_cast_expression","field_expression"}:
                continue
            words = a.logic.words(txt(n))
            if self.result in words or not words & scope.keys() or len(n.text)>90:
                continue
            ty = types.infer(txt(n),scope)
            if ty and n.type != "binary_expression":
                pool.setdefault(ty,[]).append(txt(n))
        for ty,terms in pool.items():
            if re.fullmatch(r"(?:[iu](?:8|16|32|64|128|size)|int|bool)",ty):
                for op in sorted(operators):
                    terms.extend(op+"("+name+")" for name,t in scope.items() if t==ty and
                                 (op!="-" or ty.startswith("i")) and (op!="!" or ty!="int"))
        wanted = predicates(self.goals)
        for decl in search.cat.rules:
            ret = origins.result_name(decl)
            if decl.library or decl is target or not ret or decl.result != target.result or len(decl.params)>3:
                continue
            owner = search.cat.call_owner(decl,target)
            if not owner:
                continue
            pres,posts = a.j.clauses(decl,"requires"),a.j.clauses(decl,"ensures")
            if not any(ret in a.logic.words(txt(n)) for n in posts):
                continue
            shared = wanted & predicates(posts)
            if wanted and not shared:
                continue
            domains = [list(dict.fromkeys(pool.get(decl.owner if k=="self" else t, ())))[:5] for k,t in decl.params.items()]
            for values in islice(product(*domains),16):
                env = dict(zip(decl.params,values))
                try:
                    before = tuple(pre.substitute(n,env) for n in pres)
                    after = tuple(pre.substitute(n,{**env,ret:self.witness}) for n in posts)
                except ValueError:
                    continue
                if "self" in env:
                    call = "("+env["self"]+")."+decl.name+"("+", ".join(v for k,v in env.items() if k!="self")+")"
                else:
                    call = owner+"("+", ".join(values)+")"
                self.options.append(Application(owner,env,call,before,after,len(shared)))
        self.options.sort(key=lambda o:(-o.match,len(o.before),len(o.call),o.call))
        self.options=self.options[:12]

    def source(self, statements):
        body = "{\n"+"\n".join(statements)+"\n"+self.witness+"\n}"
        return (self.s.raw[:self.site.start_byte]+body.encode()+self.s.raw[self.site.end_byte:]).decode()

    def variants(self, app):
        assign = "let "+self.witness+" = "+app.call+";"
        yield self.source([assign])
        reveals = set()
        env = {self.result:self.witness}
        try:
            target = [compiler.lower(self.s,n,env,reveals,9) for n in self.goals]
            def lower(raw):
                return compiler.lower(self.s,a.logic.fs.node(raw),{},reveals,9)
            facts = [lower(txt(n)) for n in self.facts]
            needs = [lower(x) for x in app.before]
            evidence = [lower(x) for x in app.after]
        except (ValueError, RecursionError):
            return
        if not any(re.search(r"<<|>>|\^|(?<!&)&(?!&)|\|(?=[^|])",x) for x in [*target,*evidence]):
            return
        steps = ["reveal("+v+");" for v in sorted(reveals)]
        steps.extend(prove(n,"bit_vector",facts) for n in needs)
        steps.append(assign)
        for n in target:
            steps.append(prove(n,"bit_vector",[*facts,*evidence]))
        yield self.source(steps)

    def run(self,check,request,rec):
        if not self.options:
            return False
        rec["witness_transport"] = {"applications":len(self.options)}
        def attempt(i,stage):
            for source in self.variants(self.options[i]):
                if check(source,[stage,"witness_transport",str(i)]):
                    rec["stage"] = stage
                    return True
            return False
        for i in range(min(2,len(self.options))):
            if attempt(i,"program"):
                return True
        remaining = list(range(2,len(self.options)))
        if remaining:
            card = dict(wanted=[txt(n) for n in self.goals],given=[txt(n) for n in self.facts],
                        applications={str(i):dict(call=self.options[i].call,gives=self.options[i].after) for i in remaining})
            prompt = 'Choose up to two applications whose returned witness satisfies the goal. Reply as {"ids":[integer,...]}.\n'
            reply = request(prompt+json.dumps(card),"witness_transport",80)
            try:
                obj = json.loads(reply.strip().removeprefix("```json").removesuffix("```").strip())
            except ValueError:
                return True
            ids = obj.get("ids") if isinstance(obj,dict) else None
            if isinstance(ids,list):
                for i in ids[:2]:
                    if type(i) is int and i in remaining and attempt(i,"model"):
                        break
            return True
        return False
