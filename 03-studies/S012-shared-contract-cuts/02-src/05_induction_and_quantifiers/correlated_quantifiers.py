"""Join a quantified goal and positive source contracts on consistent observer substitutions."""
from collections import deque
from dataclasses import dataclass
from functools import lru_cache
from itertools import product
import json
import re

import binding_families as binding
import trigger_preserving_factor as exact

j, p = binding.j, binding.j.p
sl = binding.backward.slicing
fs = j.fs
claim = binding.proof.claim


def visible(search, node):
    """Resolve qualified receiver types in the target scope, including same-named State methods."""
    hit = sl.decl_for(search.cat, search.target, node)
    if hit:
        return hit
    app = sl.project.guard.spec_application(node)
    if not app or not app[2]:
        return
    name, args, _ = app
    typ = search.target.params.get(fs.text(args[0]), "").removeprefix("crate::")
    if "::" not in typ:
        return
    decls = [d for d in search.cat.byname.get(name, ()) if d.mode == "spec" and not d.library and
             d.key == typ+"::"+name and len(d.params) == len(args) and search.cat.call_owner(d,search.target)]
    if len(decls) == 1:
        d = decls[0]
        body = p.arg(d.node,"body")
        if body is not None and (d.module == search.target.module or
                                 d.public and re.search(rb"\bopen\b", d.node.text[:body.start_byte-d.node.start_byte])):
            return d,args


def parts(node):
    return [n for n in sl.project.guard.conjuncts(node) if n.type not in j.sr.COMMENTS]


@dataclass
class Rule:
    quantified: str
    nodes: tuple
    bindings: dict
    guards: tuple
    result: str
    path: tuple


def positive(search, roots):
    queue = deque((v, (), (), 0) for v in roots)
    seen = set()
    handlers = []
    while queue and len(seen) < 480:
        raw, path, outer, depth = queue.popleft()
        if (raw,outer) in seen or len(raw)>4200 or depth>5:
            continue
        seen.add((raw,outer))
        n = fs.node(raw)
        if n is None:
            continue
        if n.type == "quantifier_expression" and n.text.startswith(b"forall"):
            params = next(k for k in n.named_children if k.type=="closure_parameters")
            bind = j.sr.parameters(params)
            if not 1 <= len(bind) <= 3:
                continue
            result = p.arg(n,"body")
            local = list(outer)
            while (pair := p.binary(result,"==>")):
                local.extend(fs.text(x) for x in parts(pair[0]))
                result = p.unwrap(pair[1])
            handlers.append(Rule(raw,tuple(n for g in local if (n:=fs.node(g)) is not None),
                                 bind,tuple(local),fs.text(result),path))
            continue
        conjuncts = parts(n)
        if len(conjuncts)>1:
            queue.extend((fs.text(c), path, outer, depth) for c in conjuncts)
            continue
        guard = p.binary(n,"==>")
        if guard:
            queue.append((fs.text(guard[1]),path,(*outer,fs.text(guard[0])),depth))
            continue
        hit = visible(search,n)
        if hit:
            decl, args = hit
            body = sl.project.spec.simple(decl)
            if body is not None:
                env = dict(zip(decl.params,map(fs.text,args)))
                def project(n, guards):
                    n = p.unwrap(n)
                    if n.type=="block":
                        code = [c for c in n.named_children if c.type not in j.sr.COMMENTS]
                        if len(code)==1:
                            yield from project(code[0],guards)
                        return
                    if n.type=="big_and_expression" or p.binary(n,"&&"):
                        for part in parts(n):
                            yield from project(part,guards)
                        return
                    antecedent=p.binary(n,"==>")
                    if antecedent:
                        yield from project(antecedent[1],(*guards,fs.replace(antecedent[0],env)))
                        return
                    yield fs.replace(n,env),(*path,raw),guards,depth+1
                try:
                    queue.extend(project(body,outer))
                except ValueError:
                    continue
    return handlers


def relation_key(raw):
    return re.sub(r"\s+","",raw).replace("===","==")


@lru_cache(maxsize=8192)
def terms(raw):
    node = fs.node(raw)
    return set() if node is None else {relation_key(fs.text(q)) for q in j.subterms(node)
                          if q.type in ("call_expression","index_expression","field_expression","binary_expression")}


def instantiate(raw, env):
    n = fs.node(raw)
    if n is None:
        raise ValueError("ill-formed instance")
    return fs.replace(n,env)


@dataclass
class Frame:
    goal: str
    guards: tuple
    bind: dict
    prefix: str
    suffix: str

    def wrap(self, body):
        return self.prefix+body+self.suffix


def frames(search, posts):
    types = binding.types.TermTypes(search.cat,search.target)
    for post in posts:
        qlist = positive(search,[post])
        for q in qlist[:5]:
            head = exact.quantified_head(q.quantified)
            if head:
                yield Frame(q.result,q.guards,q.bindings,head+"\n","\n}")
        if qlist:
            continue
        fac = dict(goal=post,bind={},guards=[])
        for obs,_ in binding.types.obligations(dict(params=search.target.params),types,fac):
            if obs["bind"]:
                scoped = binding.partial.Scope(obs["goal"],tuple(obs["guards"]),tuple(obs["bind"].items()))
                left,right = scoped.wrap("/*hole*/").split("/*hole*/")
                yield Frame(obs["goal"],tuple(obs["guards"]),obs["bind"],left,right)
        yield Frame(post,(),{},"","")


def options(search):
    req = [fs.text(n) for n in j.clauses(search.target,"requires")]
    posts = [fs.text(n) for n in j.clauses(search.target,"ensures")]
    rules = positive(search,req)
    result = {}
    for frame in frames(search,posts):
        scope = {**search.target.params, **frame.bind}
        observed = set().union(*(terms(v) for v in [frame.goal,*frame.guards]))
        known = {relation_key(v) for v in [*req,*frame.guards]}
        for rule in rules:
            # A single map is substituted into every occurrence and every guard of the source rule.
            # Restrict symbolic assignments to sort-compatible caller locals or pointwise goal binders.
            pools = [[k for k,ty in scope.items() if ty==src or not ty or not src or
                      ty.removeprefix("crate::")==src.removeprefix("crate::")]
                     for src in rule.bindings.values()]
            for values in product(*pools):
                if frame.bind and not set(values).intersection(frame.bind):
                    continue
                mapping = dict(zip(rule.bindings,values))
                try:
                    local = [instantiate(v,mapping) for v in rule.guards]
                    post = instantiate(rule.result,mapping)
                except ValueError:
                    continue
                if post in local or sum(map(len,local))+len(post)>1700:
                    continue
                key = relation_key(post)
                if key in known:
                    continue
                hit = key==relation_key(frame.goal)
                shared = observed.intersection(set().union(*(terms(v) for v in [post,*local])))
                if not shared or not hit and not (terms(post)&observed):
                    continue
                new = [v for v in local if relation_key(v) not in known]
                # A direct match must preserve a nontrivial occurrence or a guard at the selected substitution.
                score=(hit,len(set(values)),sum(relation_key(x) in known for x in local),
                       len(shared),-len(new),-len(rule.path))
                item = Row(frame,rule.path,post,tuple(new),tuple(mapping.items()),score)
                ident=(frame.prefix,post,item.needs,item.path)
                if ident not in result or result[ident].score < score:
                    result[ident]=item
    rows = sorted(result.values(),key=lambda row:row.score,reverse=True)
    # Avoid filling the local interface with syntactic permutations of the same rule and goal.
    keep, seen = [],set()
    for row in rows:
        key=(row.frame.goal,row.path,row.post,row.needs)
        if key not in seen:
            keep.append(row)
            seen.add(key)
        if len(keep)==4:
            break
    return keep


@dataclass
class Row:
    frame: Frame
    path: tuple
    post: str
    needs: tuple
    binding: tuple
    score: tuple

    def body(self, mode):
        steps = [claim(v) for v in self.path]
        if mode=="guards":
            steps.extend(claim(v) for v in self.needs)
        if mode=="implication" and self.needs:
            pre=" && ".join("("+v+")" for v in self.needs)
            steps.append(claim("("+pre+") ==> ("+self.post+")"))
        else:
            steps.append(claim(self.post))
        return self.frame.wrap("\n".join(steps))


def question(rows):
    lines = ["Choose one contract instance. Return JSON with row (its number) and optional bridge "
             "(one short Boolean relation between displayed terms that helps establish its guards). "
             "The compiler keeps that binding fixed and enumerates ways to apply the instance."]
    for i,row in enumerate(rows,1):
        entry = [f"Row {i}. Goal {row.frame.goal}", "Bindings "+str(dict(row.binding)),
                 "Conclusion "+row.post]
        if row.frame.guards:
            entry.append("In scope "+" && ".join(row.frame.guards))
        if row.needs:
            entry.append("Needs "+" && ".join(row.needs))
        piece="\n".join(entry)
        if len("\n".join(lines))+len(piece)>3300:
            break
        lines.append(piece)
    return "\n".join(lines),len(lines)-1


def choice(raw,count):
    try:
        item=json.loads(re.sub(r"^\s*```(?:json)?\s*|\s*```\s*$","",raw.strip()))
        selected=item["row"]
    except (ValueError,KeyError,TypeError):
        return None
    if type(selected) is int and 1<=selected<=count:
        return selected-1, item.get("bridge")


def local_bridge(raw, prompt):
    if not isinstance(raw,str) or not raw.strip() or len(raw)>240:
        return ""
    n=fs.node(raw)
    if n is None or n.has_error or not binding.proof.boolean(raw):
        return ""
    if not set(re.findall(r"[A-Za-z_]\w*",raw)) <= set(re.findall(r"[A-Za-z_]\w*",prompt)):
        return ""
    if any(q.type in ("block","macro_invocation","closure_expression","quantifier_expression",
                      "assignment_expression","return_expression") for q in p.rep.walk(n)):
        return ""
    return fs.text(n)


def enumeration(rows,selected=None,bridge=""):
    seen=set()
    for i,row in enumerate(rows):
        if selected is not None and i!=selected:
            continue
        for mode in ("guards","implication","conclusion"):
            body=row.body(mode)
            for extra in ([bridge,""] if bridge else [""]):
                candidate=(row.frame.prefix+claim(extra)+"\n"+body[len(row.frame.prefix):]) if extra else body
                if candidate not in seen:
                    seen.add(candidate)
                    yield i,mode,extra,candidate
