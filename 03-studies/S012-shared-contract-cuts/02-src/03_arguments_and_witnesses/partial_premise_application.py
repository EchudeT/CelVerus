"""Recover remaining typed inputs after matching an entire conclusion and its caller premises."""
from dataclasses import dataclass
from itertools import product
import re

import premise_observations as obs

j,p,fs=obs.j,obs.p,obs.fs


def aligned(pattern,actual,variables,env,scope=None):
    """Structural matching modulo renaming of closure/quantifier binders, with a capture check."""
    pattern,actual=p.unwrap(pattern),p.unwrap(actual)
    scope=scope or {}
    symbol=fs.text(pattern) if pattern.type in ("identifier","self") else None
    if symbol in scope:
        return actual.type=="identifier" and fs.text(actual)==scope[symbol]
    if symbol in variables:
        raw=fs.text(actual)
        if set(scope.values()) & j.sr.words(raw):
            return False
        if symbol in env:
            return j.normalized(env[symbol])==j.normalized(raw)
        env[symbol]=raw
        return True
    if pattern.type!=actual.type:
        return False
    if pattern.type in j.sr.BINDERS:
        a=next((x for x in pattern.named_children if x.type=="closure_parameters"),None)
        b=next((x for x in actual.named_children if x.type=="closure_parameters"),None)
        if a is None or b is None:
            return False
        left,right=j.sr.parameters(a),j.sr.parameters(b)
        if not left or len(left)!=len(right):
            return False
        if any(x and y and x!=y for x,y in zip(left.values(),right.values())):
            return False
        if pattern.type=="quantifier_expression" and pattern.text.split(b"|",1)[0].strip()!=actual.text.split(b"|",1)[0].strip():
            return False
        return aligned(pattern.named_children[-1],actual.named_children[-1],variables,env,{**scope,**dict(zip(left,right))})
    if pattern.type in ("block","match_expression","let_declaration"):
        return fs.text(pattern)==fs.text(actual)
    ignore=j.sr.COMMENTS|{"attribute_item","inner_attribute_item",","}
    a=[n for n in pattern.children if n.type not in ignore]
    b=[n for n in actual.children if n.type not in ignore]
    if not a and not b:
        return pattern.text==actual.text
    return len(a)==len(b) and all(aligned(x,y,variables,env,scope) for x,y in zip(a,b))


def derive(search,d,seed,req):
    states=[(seed,())]
    for i,formal in enumerate(j.clauses(d,"requires")):
        choices={}
        for current,evidence in states:
            choices.setdefault(tuple(sorted(current.items())),(current,evidence))
            for actual in req:
                candidate=dict(current)
                if aligned(formal,actual,d.params,candidate):
                    key=tuple(sorted(candidate.items()))
                    if key not in choices or len(choices[key][1])<=len(evidence):
                        choices[key]=(candidate,(*evidence,i))
        states=sorted(choices.values(),key=lambda v:(-len(v[0]),-len(v[1])))[:8]
    return states


def enum_values(search,typ):
    # Only fieldless enums declared at the crate root are rendered using this short path.
    if not re.fullmatch(r"[A-Z]\w*",typ):
        return []
    root=search.target.node
    while root.parent:
        root=root.parent
    for n in p.rep.walk(root):
        if n.type!="enum_item" or fs.text(p.arg(n,"name"))!=typ:
            continue
        parent=n.parent
        while parent is not None and parent.type!="mod_item":
            parent=parent.parent
        if parent is not None:
            continue
        variants=[v for v in p.arg(n,"body").named_children if v.type=="enum_variant"]
        if 1<=len(variants)<=8 and all(len(v.named_children)==1 for v in variants):
            return [typ+"::"+fs.text(v.named_children[0]) for v in variants]
    return []


def typed_terms(search,req):
    types=obs.old.binding.types.TermTypes(search.cat,search.target)
    scope=search.target.params
    bank={k:v for k,v in scope.items() if v}
    for n in req:
        for q in obs.observers(fs.text(n)):
            raw=fs.text(q)
            if raw in bank or len(raw)>120:
                continue
            typ=types.infer(raw,scope)
            if not typ and q.type=="call_expression":
                app=obs.old.sl.project.guard.spec_application(q)
                if app and app[2] and fs.text(app[1][0]) in scope:
                    candidates={d.result for d in search.cat.byname.get(app[0],()) if not d.library and
                                d.mode=="spec" and len(d.params)==len(app[1]) and d.result}
                    if len(candidates)==1:
                        typ=candidates.pop()
            if typ:
                bank[raw]=typ
    return bank


def domain(search,typ,bank):
    direct=[expr for expr,sort in bank.items() if sort==typ]
    if direct:
        return direct[:6]
    if opt:=re.fullmatch(r"Option<([\w:]+)>",typ):
        return ["None",*("Some("+v+")" for v in domain(search,opt[1],bank))][:6]
    if tup:=re.fullmatch(r"\(\s*([^,()]+)\s*,\s*([^,()]+)\s*\)",typ):
        domains=[domain(search,t.strip(),bank) for t in tup.groups()]
        return ["("+", ".join(pair)+")" for pair in product(*domains)][:12]
    return enum_values(search,typ)


@dataclass
class Application:
    name: str
    decl: object
    bound: dict
    evidence: tuple
    holes: dict
    score: tuple

    def bindings(self,condition=None):
        for values in product(*self.holes.values()):
            args=dict(zip(self.holes,values))
            if condition and args.get(condition[0])!=condition[1]:
                continue
            yield {**self.bound,**args}

    def render(self,args,*,typed_holes=False):
        # Typed aliases let the Verus parser infer higher-order calls and check each actual in scope.
        names={}
        definitions=[]
        for i,(k,typ) in enumerate(self.decl.params.items()):
            simple=args[k].isidentifier() or len(args[k])<65 and "|" not in args[k]
            if simple and not (typed_holes and k in self.holes):
                names[k]=args[k]
            else:
                alias="premise_arg_"+str(i)
                names[k]=alias
                definitions.append("let "+alias+": "+typ+" = "+args[k]+";")
        call=j.ct.induction.branch.call_text(self.decl.name if "self" in names else self.name,self.decl.params,names)
        return "\n".join([*definitions,call]),definitions,names


def candidates(search):
    req=j.clauses(search.target,"requires")
    posts=j.clauses(search.target,"ensures")
    found=[]
    bank=None
    for d in search.cat.rules:
        if d.library or d is search.target or d.result or not 2<=len(d.params)<=10:
            continue
        path=search.cat.call_owner(d,search.target)
        if not path:
            continue
        for post in j.clauses(d,"ensures"):
            for goal in posts:
                seed={}
                if not aligned(post,goal,d.params,seed) or not seed or len(seed)==len(d.params):
                    continue
                specificity=sum(1 for n in obs.observers(fs.text(post)) if n.type=="call_expression")
                for bound,evidence in derive(search,d,seed,req):
                    missing=[k for k in d.params if k not in bound]
                    if not evidence or len(missing)>2:
                        continue
                    if bank is None:
                        bank=typed_terms(search,req)
                    holes={k:domain(search,d.params[k],bank) for k in missing}
                    size=1
                    for choices in holes.values():
                        size*=len(choices)
                    if 0<size<=36:
                        score=(specificity,len(evidence),len(bound),-size)
                        found.append(Application(path,d,bound,evidence,holes,score))
    return sorted(found,key=lambda a:a.score,reverse=True)[:1]
