"""Group complete, signature-correct producer calls by the residual they are meant to discharge."""
from collections import defaultdict
from dataclasses import dataclass
from functools import lru_cache
from itertools import islice, product
import json
import re

import backward_contract_tree as backward
import binding_closure as types
import contract_argument_holes as partial

j, join, proof = backward.j, backward.join, backward.proof
LIMIT = 4
COMPARE = {"==","===","=~=","<==>"}
WEAK = COMPARE | {"&&","||","==>","<","<=",">",">="}


def match(pattern, actual, bindings, arithmetic):
    """Structural unification, extended by permutation and an omitted identity operand."""
    name=pattern[0]
    if name.startswith("$"):
        symbol=name[1:]
        if symbol not in bindings or bindings[symbol]==actual:
            yield {**bindings,symbol:actual}
        return
    if len(pattern)==1:
        if pattern==actual:
            yield bindings
        return
    if name==actual[0] and len(pattern)==len(actual):
        orders=[actual[1:]]
        if len(actual)==3 and (name in COMPARE or arithmetic and name in ("+","*")) and actual[1]!=actual[2]:
            orders.append(actual[:0:-1])
        for args in orders:
            states=[bindings]
            for lhs,rhs in zip(pattern[1:],args):
                states=[s for m in states for s in islice(match(lhs,rhs,m,arithmetic),8)][:12]
            yield from states
    if arithmetic and name in ("+","*") and len(pattern)==3:
        identity=("0",) if name=="+" else ("1",)
        for var,other in (pattern[1:],pattern[:0:-1]):
            if len(var)==1 and var[0].startswith("$"):
                for bound in match(var,identity,bindings,arithmetic):
                    yield from match(other,actual,bound,arithmetic)


@lru_cache(maxsize=8192)
def normalized(shape, arithmetic):
    if len(shape)==1:
        return shape
    head,*children=shape
    args=[normalized(c,arithmetic) for c in children]
    if arithmetic and len(args)==2:
        a,b=args
        unit={"+":("0",),"*":("1",)}.get(head)
        if unit is not None and unit in args:
            return a if b==unit else b
        if head=="%" and a==("0",):
            return a
    if head in COMPARE or arithmetic and head in ("+","*"):
        args.sort()
    return (head,*args)


@lru_cache(maxsize=4096)
def patterns(decl):
    found=[]
    for rule in join.rules(decl):
        if len(rule.variables)>8:
            continue
        for pos,n in enumerate(j.subterms(rule.post)):
            shape=j.form(n,rule.variables)
            if len(shape)<2 or (pos and shape[0] in WEAK):
                continue
            if not any(v[0].startswith("$") for v in j.ct.w.walkterm(shape)):
                continue
            found.append((shape,pos==0,rule))
    return found


@dataclass
class Family:
    branch: object
    decl: object
    path: str
    rows: list
    score: tuple

    def body(self,row):
        return self.branch.body(row["call"]+"\n"+proof.claim(self.branch.goal))


class Space:
    def __init__(self,search):
        self.tree=backward.Tree(search)
        self.ev=self.tree.ev
        self.types=types.TermTypes(search.cat,search.target)
        self.index=defaultdict(list)
        for d in self.ev.cat.rules:
            path=self.ev.cat.call_owner(d,search.target)
            if d is search.target or not path or len(d.params)>6:
                continue
            for shape,whole,rule in patterns(d):
                self.index[shape[0]].append((shape,whole,rule,path))

    def branches(self):
        roots=list(self.tree.roots())
        # Each continuation retains the lexical frame and its pending consumer call.
        branches=self.tree.explore(lambda:False)
        return [*roots[:5],*(b for b in branches if b.rules!=("extensionality",) and b.goal!="true")][:16]

    def families(self,branch,only=None,hints=()):
        goal=j.parse_formula(branch.goal)
        if goal is None:
            return []
        env={**self.ev.target.params,**dict(branch.bind)}
        facts=join.positive_facts(self.ev.cat,self.ev.target,branch.facts)
        known={backward.key(f.text) for f in facts}
        bank=join.table(facts)
        ts=list(j.subterms(goal))
        texts={j.form(n):j.fs.text(n) for n in ts}
        texts.update({("0",):"0",("1",):"1"})
        pool=list(dict.fromkeys([*hints,*env,*texts.values()]))
        def infer(v):
            shape=backward.key(v)
            if shape[0] in WEAK or shape[0] in ("!=","=~~="):
                return "bool"
            return self.types.infer(v,env)
        inferred={v:infer(v) for v in pool if len(v)<=110}
        groups={}
        target_shape=j.form(goal)
        target_terms={mode:{normalized(k,mode) for k in texts if len(k)>1} for mode in (False,True)}
        for pos,node in enumerate(ts):
            actual=j.form(node)
            if len(actual)<2:
                continue
            for pat,whole,rule,path in self.index.get(actual[0],()):
                d=rule.decl
                if only and path!=only:
                    continue
                arithmetic=bool(d.params) and all(t in ("int","nat") for t in d.params.values())
                if actual[0] in WEAK and not any(len(v)>1 and v[0] not in WEAK for v in j.ct.w.walkterm(pat)):
                    continue
                for m in islice(match(pat,actual,{},arithmetic),12):
                    if any(v not in texts for v in m.values()):
                        continue
                    seed={k:texts[v] for k,v in m.items()}
                    states=[(seed,())] if set(rule.variables)<=seed.keys() else join.joins(rule,seed,bank)[:4]
                    for fixed,_ in states:
                        missing=[k for k in rule.variables if k not in fixed]
                        if len(missing)>2 or any(k not in d.params for k in missing):
                            continue
                        if any(v in inferred and inferred[v] and k in d.params and
                               not partial.syntax.compatible(d.params[k],inferred[v],d) for k,v in fixed.items()):
                            continue
                        domains=[[v for v,ty in inferred.items() if ty and partial.syntax.compatible(d.params[k],ty,d)][:4]
                                 for k in missing]
                        for values in product(*domains):
                            assignment={**fixed,**dict(zip(missing,values))}
                            args=tuple(assignment[k] for k in d.params)
                            if hints:
                                rest=iter(args)
                                if not all(any(backward.key(v)==backward.key(h) for v in rest) for h in hints):
                                    continue
                            try:
                                post=j.fs.replace(rule.post,assignment)
                                needs=[j.fs.replace(n,assignment) for n in rule.pre]
                            except ValueError:
                                continue
                            if len(post)>650 or sum(map(len,needs))>850:
                                continue
                            cost=sum(backward.key(n) not in known for n in needs)
                            conclusion=normalized(backward.key(post),arithmetic)
                            desired=normalized(target_shape,arithmetic)
                            eq=conclusion==desired
                            # A supporting equality must rewrite a whole side at an actual subterm.
                            actual_terms=target_terms[arithmetic]
                            if not eq and conclusion not in actual_terms and not (
                                conclusion[0] in COMPARE and any(v in actual_terms for v in conclusion[1:])):
                                continue
                            if backward.key(post) in known or any(backward.key(n)==target_shape for n in needs):
                                continue
                            call=join.call(self.ev.cat,self.ev.target,rule,assignment)
                            if call in branch.rules:
                                continue
                            score=(not eq,not (whole and pos==0),len(missing),cost,
                                   -min(20,j.ct.w.weight(pat)),len(branch.rules),d.library,len(call))
                            rows=groups.setdefault((d,path),{})
                            if args not in rows or score<rows[args][0]:
                                rows[args]=(score,dict(args=list(args),call=call,post=post,needs=needs))
        result=[]
        for (d,path),rows in groups.items():
            best=sorted(rows.values(),key=lambda x:x[0])
            result.append(Family(branch,d,path,[r for _,r in best[:LIMIT]],best[0][0]))
        return sorted(result,key=lambda f:f.score)

    def select(self):
        families=[]
        for branch in self.branches():
            families.extend(self.families(branch)[:3])
        result=[]
        seen=set()
        for family in sorted(families,key=lambda f:f.score):
            signature=(family.path,tuple(tuple(r["args"]) for r in family.rows),family.branch.goal)
            if signature not in seen:
                seen.add(signature)
                result.append(family)
            if len(result)==3:
                break
        return result


def table(families,unused):
    records=[]
    for i,f in enumerate(families):
        rows=[r for k,r in enumerate(f.rows) if (i,k) in unused]
        if not rows:
            continue
        records.append(dict(id="P"+str(i+1),goal=f.branch.goal,lemma=f.path,params=list(f.decl.params),
                            types=list(f.decl.params.values()),bindings=[r["args"] for r in rows],
                            yields=rows[0]["post"],needs=rows[0]["needs"],
                            given=sorted(dict.fromkeys(x for x in f.branch.facts if len(x)<=220),
                                key=lambda x:(-len(proof.local.words(x)&proof.local.words(" ".join([f.branch.goal,*rows[0]["needs"]]))),len(x)))[:2]))
    return records


def question(families,unused):
    labels=", ".join(r["id"] for r in table(families,unused))
    lines=["Choose one ID from "+labels+'. Return {"id":"ID","bind":{}}. '
           "Use bind to constrain named parameters. You may propose one new short typed expression using "
           "the displayed locals and operations; the compiler supplies the other arguments."]
    for r in table(families,unused):
        if len(r["goal"])>430 or any(sum(map(len,row))>340 for row in r["bindings"]):
            return None
        lines.extend([r["id"]+" goal "+r["goal"],*("Given "+x for x in r["given"]),
                      r["lemma"]+"("+", ".join(k+": "+v for k,v in zip(r["params"],r["types"]))+")",
                      "Bindings "+json.dumps(r["bindings"],ensure_ascii=False),
                      "First row gives "+r["yields"],*("Needs "+n for n in r["needs"][:2])])
    return "\n".join(lines) if sum(map(len,lines))<=3300 else None


def selection(reply,families,unused,space,prompt):
    try:
        item=json.loads(re.sub(r"^\s*```(?:json)?\s*|\s*```\s*$","",reply.strip(),flags=re.I))
    except ValueError:
        return [],[]
    if not isinstance(item,dict) or not isinstance(item.get("id"),str):
        return [],[]
    hits=[]
    for i,f in enumerate(families):
        if item["id"] not in ("P"+str(i+1),f.path,f.decl.name):
            continue
        bind=item.get("bind",{})
        if not isinstance(bind,dict) or not bind.keys()<=f.decl.params.keys() or not all(isinstance(v,str) for v in bind.values()):
            continue
        keys=list(f.decl.params)
        candidates=[(k,r) for k,r in enumerate(f.rows) if (i,k) in unused]
        fixed={k:v for k,v in bind.items() if any(r["args"][keys.index(k)]==v for _,r in candidates)}
        candidates=[(k,r) for k,r in candidates if all(r["args"][keys.index(name)]==v for name,v in fixed.items())]
        novel=bind.keys()-fixed.keys()
        if not candidates or len(novel)>1:
            continue
        if not novel:
            hits.append(([(i,k) for k,_ in candidates],[]))
            continue
        name=next(iter(novel))
        expr=bind[name]
        env={**space.ev.target.params,**dict(f.branch.bind)}
        if not partial.values(json.dumps([expr]),prompt):
            continue
        typ=space.types.infer(expr,env)
        if not typ or not partial.syntax.compatible(f.decl.params[name],typ,f.decl):
            continue
        fresh=[]
        for _,r in candidates:
            mapping=dict(zip(keys,r["args"]))
            mapping[name]=expr
            call=j.ct.induction.branch.call_text(f.decl.name if "self" in mapping else f.path,f.decl.params,mapping)
            fresh.append((i,dict(args=list(mapping.values()),call=call)))
        hits.append(([],fresh))
    return hits[0] if len(hits)==1 else ([],[])


def abbreviated(search,body):
    prefix=b"verus! { proof fn probe() {\n"
    block=body.encode()
    tree=j.p.rep.syntax().parse(prefix+block+b"\n} }").root_node
    if tree.has_error:
        return
    for n in j.p.rep.walk(tree):
        if n.type!="call_expression":
            continue
        fn=j.p.arg(n,"function")
        if fn is None or fn.type not in ("scoped_identifier","identifier"):
            continue
        name=j.fs.text(fn)
        actual=tuple(j.fs.text(a) for a in j.p.call(n)[1])
        matches=[]
        for d in search.cat.byname.get(name.split("::")[-1],()):
            if d is search.target or d.mode!="proof" or "self" in d.params:
                continue
            path=search.cat.call_owner(d,search.target)
            if path and (name==path or (name==d.name and d.module==search.target.module)):
                matches.append((path,d))
        if len(matches)==1 and 0<len(matches[0][1].params)-len(actual)<=2:
            yield n.start_byte-len(prefix),n.end_byte-len(prefix),matches[0][0],actual


def elaborations(space,branch,body,hole):
    lo,hi,path,hints=hole
    for family in space.families(branch,path,hints):
        for row in family.rows:
            raw=body.encode()
            patched=raw[:lo]+row["call"].removesuffix(";").encode()+raw[hi:]
            yield patched.decode(),row
