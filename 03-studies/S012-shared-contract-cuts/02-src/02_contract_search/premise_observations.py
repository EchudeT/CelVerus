"""Instantiate repository premises by joining observations at scoped syntax-tree positions."""
from collections import defaultdict
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations
import json
import re

import correlated_quantifiers as old

j, p, fs = old.j, old.p, old.fs
join = old.binding.join
OBSERVATIONS = {"call_expression", "index_expression", "field_expression", "type_cast_expression",
                "binary_expression", "unary_expression", "view_expression"}
BARRIERS = j.sr.BINDERS | {"match_expression", "let_declaration", "block", "macro_invocation"}


@lru_cache(maxsize=4096)
def observers(raw):
    root = fs.node(raw)
    if root is None or root.has_error:
        return ()
    found = {}
    todo = [root]
    while todo and len(found) < 60:
        n=p.unwrap(todo.pop())
        if n.type in BARRIERS:
            continue
        if n.type in OBSERVATIONS:
            value=fs.text(n)
            if len(value)<=440:
                found.setdefault(value,n)
        kids=n.named_children
        if n.type=="call_expression":
            fn=p.arg(n,"function")
            kids=p.call(n)[1]
            if fn.type=="field_expression":
                kids=[p.arg(fn,"value"),*kids]
        todo.extend(reversed(kids))
    return tuple(found.values())


@dataclass
class Contract:
    name: str
    variables: tuple
    needs: tuple
    result: str
    declaration: object = None


def contracts(search, req):
    for rule in old.positive(search,req):
        yield Contract(rule.path[-1] if rule.path else rule.quantified,
                       tuple(rule.bindings),rule.guards,rule.result)
    for d in search.cat.rules:
        if d.library or d is search.target or d.result or len(d.params)>8:
            continue
        path=search.cat.call_owner(d,search.target)
        if not path:
            continue
        for rule in join.rules(d):
            if len(rule.variables)<=8:
                yield Contract(path,rule.variables,tuple(fs.text(q) for q in rule.pre),fs.text(rule.post),d)


def bank(frame,req):
    actual=defaultdict(dict)
    for source,weight in [(frame.goal,3),*((g,2) for g in frame.guards),*((r,1) for r in req)]:
        for n in observers(source):
            shape=j.form(n)
            if len(shape)>1:
                actual[shape[0]].setdefault(fs.text(n),(n,weight))
    return actual


def substitutions(contract, actual, include_premises):
    # Keep the provenance of each partial substitution. A second observation must be distinct
    # on both sides and agree on every common column before it can supply additional bindings.
    sources=[(-1,contract.result)]
    if include_premises:
        sources.extend(enumerate(contract.needs))
    seeds={}
    variables=set(contract.variables)
    for pos,raw in sources:
        for n in observers(raw):
            if not variables & j.sr.words(fs.text(n)):
                continue
            shape=j.form(n,variables)
            if len(shape)<2:
                continue
            for text,(observed,weight) in actual.get(shape[0],{}).items():
                env=join.unify(n,observed,contract.variables,{})
                if not env:
                    continue
                identity=(pos,fs.text(n),text,tuple(sorted(env.items())))
                seeds[identity]=(env,(pos,fs.text(n),text,weight))
    candidates=sorted(seeds.values(),key=lambda x:(-len(x[0]),-x[1][3],-len(x[1][1]),x[1][2]))[:36]
    found={}
    def retain(env, anchors):
        if set(env)!=variables or not any(a[3]>=2 for a in anchors):
            return
        for pos in {a[0] for a in anchors}:
            key=(tuple(sorted(env.items())),pos)
            local=[a for a in anchors if a[0]==pos]
            quality=(sum(a[3]>=2 for a in local),sum(len(a[1]) for a in local),sum(a[3] for a in anchors))
            if key not in found or found[key][0]<quality:
                found[key]=(quality,env,anchors)
    for env,anchor in candidates:
        retain(env,(anchor,))
    for (left,a),(right,b) in combinations(candidates,2):
        if a[1]==b[1] or a[2]==b[2] or any(j.normalized(left[k])!=j.normalized(right[k]) for k in left.keys() & right.keys()):
            continue
        retain({**left,**right},(a,b))
    return [(env,anchors) for _,env,anchors in sorted(found.values(),key=lambda x:x[0],reverse=True)[:12]]


@dataclass
class Instance:
    frame: object
    source: str
    mapping: dict
    guard: str
    post: str
    call: str
    anchors: tuple
    score: tuple

    def bodies(self):
        if self.guard:
            yield "guard",self.frame.wrap(old.claim(self.guard))
        if self.call:
            yield "call",self.frame.wrap(self.call)
            if self.guard:
                yield "guard_call",self.frame.wrap(old.claim(self.guard)+"\n"+self.call)
        elif self.guard!=self.post:
            yield "instantiate",self.frame.wrap(old.claim(self.post))


def families(search,include_premises=True):
    req=[fs.text(n) for n in j.clauses(search.target,"requires")]
    posts=[fs.text(n) for n in j.clauses(search.target,"ensures")]
    rules=list(contracts(search,req))
    grouped=defaultdict(dict)
    for frame in old.frames(search,posts):
        obs=bank(frame,req)
        exposed={text for bucket in obs.values() for text,(_,weight) in bucket.items() if weight>=2}
        known={old.relation_key(g) for g in [*frame.guards,*req]}
        goal=old.relation_key(frame.goal)
        for c in rules:
            for env,anchors in substitutions(c,obs,include_premises):
                try:
                    post=old.instantiate(c.result,env)
                except ValueError:
                    continue
                call=""
                if c.declaration:
                    d=c.declaration
                    call=j.ct.induction.branch.call_text(d.name if "self" in d.params else c.name,d.params,env)
                head=old.relation_key(post)==goal
                positions={a[0] for a in anchors if a[0]>=0}
                # Observations on a conclusion may identify the call even if a guard is absent.
                for idx in (sorted(positions) or [-1]):
                    try:
                        guard=old.instantiate(c.needs[idx],env) if idx>=0 else ""
                    except ValueError:
                        continue
                    fresh=bool(guard and old.relation_key(guard) not in known)
                    if not fresh and not call and (head or old.relation_key(post) in known):
                        continue
                    if not fresh:
                        guard=""
                    if not guard and not call and len(post)>430 or len(guard)>650:
                        continue
                    related=sum(a[3]>=2 for a in anchors)
                    overlaps={fs.text(n) for n in observers(guard)} & exposed if guard else set()
                    score=(head, bool(call and head), sum(len(term) for term in overlaps),
                           bool(fresh and related==2),related,
                           max(a[3] for a in anchors),bool(fresh),sum(len(v[1]) for v in anchors),-len(guard))
                    row=Instance(frame,c.name,env,guard,post,call,anchors,score)
                    key=(c.name,c.needs[idx] if guard else "use")
                    ident=(frame.prefix,frame.suffix,row.guard,row.call,row.post)
                    previous=grouped[key].get(ident)
                    if previous is None or previous.score<score:
                        grouped[key][ident]=row
    ordered=[sorted(items.values(),key=lambda x:x.score,reverse=True)[:3] for items in grouped.values()]
    return sorted(ordered,key=lambda group:group[0].score,reverse=True)[:3]


def compact(raw,limit):
    return raw if len(raw)<=limit else raw[:limit-1]+"…"


def menu(groups):
    lines=['Choose one relation family. Return only {"family":1}. Each family fixes a contract premise or call; '
           'the compiler will try its consistent substitutions. Choose the relation that helps derive the goal.']
    for i,group in enumerate(groups,1):
        r=group[0]
        lines.extend([f"{i}. Goal "+compact(r.frame.goal,240),
                      "Contract "+compact(r.call or r.source,180),
                      "Prove or use "+compact(r.guard or r.post,490),
                      "Observed "+" ; ".join(compact(a[2],100) for a in r.anchors)])
    return "\n".join(lines)


def selection(text,size):
    try:
        k=json.loads(re.sub(r"^\s*```(?:json)?\s*|\s*```\s*$","",text.strip()))["family"]
    except (TypeError,ValueError,KeyError):
        return None
    return k-1 if type(k) is int and 1<=k<=size else None
