"""Factor a proof into composable clause certificates and residuals of visible contracts."""
from dataclasses import dataclass, field
from itertools import product
import re

import local_rule_space as lib
import recursive_residuals as rec

p, fs, sr, j = lib.p, lib.fs, lib.sr, lib.j
words = sr.words


def distinct(xs):
    return list(dict.fromkeys(xs))


def formula(node):
    return " ".join(node.text.decode().split())


def quant(raw):
    """Open one positive binder and its guard, retaining the rest as one logical goal."""
    n=fs.node(raw)
    if n is None or n.type!="quantifier_expression" or not n.text.startswith(b"forall"):
        return {},[],raw
    params=next((c for c in n.named_children if c.type=="closure_parameters"),None)
    bind=sr.parameters(params) if params else {}
    if not bind:
        return {},[],raw
    body=p.arg(n,"body")
    sides=p.binary(body,"==>")
    return (bind,[fs.text(sides[0])],fs.text(sides[1])) if sides else (bind,[],fs.text(body))


def wrap(bind,guards,goal,inner):
    return lib.wrap(bind,guards,goal,inner)[0] if bind or guards else inner


def normal(raw):
    return re.sub(r"\s+","",raw)


def path(cat,d,t):
    name=cat.call_owner(d,t)
    if "self" in d.params and (name or d.kind=="trait_item" or d.module==t.module):
        return "."+d.name
    return name


def applications(n):
    for sub in p.rep.walk(n):
        if sub.type=="call_expression":
            ref=rec.induction.spec_application(sub)
            if ref:
                yield sub,ref


def reachable(cat,t,raws):
    roots=[fs.node(r) for r in raws]
    queue=[(t,n,0) for n in roots if n is not None]
    seen=set()
    result=[]
    while queue and len(result)<48:
        owner,n,depth=queue.pop(0)
        for sub,ref in applications(n):
            if (sub.start_byte,sub.end_byte,owner,depth,fs.text(sub)) in seen:
                continue
            seen.add((sub.start_byte,sub.end_byte,owner,depth,fs.text(sub)))
            match=rec.definition(cat,owner,sub)
            if not match:
                continue
            decl,env=match
            if any(d is decl and vals==env for d,vals,_ in result):
                continue
            result.append((decl,env,depth))
            body=p.arg(decl.node,"body")
            if depth<2 and len(body.text)<3800:
                try:
                    reduced=fs.node(rec.app.subst(body,env))
                except ValueError:
                    reduced=None
                if reduced is not None:
                    queue.append((decl,reduced,depth+1))
    return result


def proof_defs(cat,t,goal,facts):
    focus=words(goal)
    given=words(" ".join(facts))
    bank=[]
    for d in cat.rules:
        if d.library or d is t or d.result or len(d.params)>9 or not (pn:=path(cat,d,t)):
            continue
        posts=j.clauses(d,"ensures")
        if not posts:
            continue
        requires=j.clauses(d,"requires")
        heads={h.split("::")[-1] for n in posts for _,(h,_,_) in applications(n)}
        preheads={h.split("::")[-1] for n in requires for _,(h,_,_) in applications(n)}
        score=3*len(heads&focus)+2*len(preheads&given)+len(set(d.params)&t.params.keys())
        bank.append((score,d,pn))
    return [(d,pn) for _,d,pn in sorted(bank,key=lambda v:-v[0])[:6]]


def lookup_terms(goal,facts,scope,defs):
    pool=dict(scope)
    for raw in [goal,*facts]:
        n=fs.node(raw)
        if n is None:
            continue
        for s in j.subterms(n):
            if s.type in ("call_expression","field_expression","index_expression","type_cast_expression","integer_literal"):
                pool.setdefault(fs.text(s),"")
    for d,env,_ in defs:
        body=p.arg(d.node,"body")
        for s in p.rep.walk(body):
            if s.type not in ("field_expression","call_expression","index_expression"):
                continue
            try:
                v=rec.app.subst(s,env)
            except ValueError:
                continue
            if len(v)<110 and words(v)&scope.keys():
                pool.setdefault(v,"")
        for local,val in env.items():
            if val in pool:
                ty=d.owner if local=="self" else d.params[local]
                if ty and not pool[val]:
                    pool[val]=ty
    for x in pool:
        n=fs.node(x)
        if n is not None and n.type=="call_expression" and not pool[x]:
            head=rec.induction.spec_application(n)
            ds=[d for d,_,_ in defs if head and d.name==head[0].split("::")[-1]]
            if ds:
                pool[x]=ds[0].result
    return pool


def fits(ty,actual):
    return normal(ty).lstrip("&")==normal(actual).lstrip("&")


@dataclass
class Apply:
    call:str
    needs:tuple
    score:float


def ground(cat,t,scope,goal,facts,defs,laws):
    pool=lookup_terms(goal,facts,scope,defs)
    obs=[n for r in [goal,*facts] if (n:=fs.node(r)) is not None]
    points=[(j.form(s),fs.text(s)) for n in obs for s in j.subterms(n)]
    phrases=dict(points)
    out={}
    for d,pn in laws:
        pre=j.clauses(d,"requires")
        post=j.clauses(d,"ensures")
        fixed={k:{} for k in d.params}
        for n in [*pre,*post]:
            for pat in j.subterms(n):
                form=j.form(pat,d.params)
                if len(form)<2:
                    continue
                for value,_ in points:
                    if value[0]!=form[0]:
                        continue
                    binds={}
                    if j.ct.w.unify(form,value,binds):
                        for k,v in binds.items():
                            if k in fixed and v in phrases:
                                name=phrases[v]
                                fixed[k][name]=max(fixed[k].get(name,0),3 if pat==n else 1)
        domains=[]
        for k,declared in d.params.items():
            ty=d.owner if k=="self" and d.kind!="trait_item" else declared
            alt=[]
            for term,actual in pool.items():
                evidence=fixed[k].get(term,0)
                if actual and not fits(ty,actual) and ty not in ("Self","&Self") and ty not in d.generics:
                    if actual in ("int","nat") and ty in ("int","nat"):
                        expr="("+term+" as "+ty+")"
                    else:
                        continue
                else:
                    expr=term
                score=5*evidence+5*int(bool(actual) and fits(ty,actual))+2*(term==k)+0.4*(term in scope)
                if score:
                    alt.append((score,expr))
            domains.append(sorted(alt,key=lambda v:(-v[0],len(v[1])))[:3])
        if len(domains)>5:
            domains=[v[:1] if len(v)<2 or v[0][0]>v[1][0] else v[:2] for v in domains]
        ranked=sorted(product(*domains),key=lambda v:-sum(a for a,_ in v))[:14]
        for choices in ranked:
            args=[v for _,v in choices]
            env=dict(zip(d.params,args))
            try:
                needs=tuple(rec.app.subst(n,env) for n in pre)
                results=[rec.app.subst(n,env) for n in post]
            except ValueError:
                continue
            call=("("+args[0]+")"+pn+"("+", ".join(args[1:])+")" if pn.startswith(".")
                  else pn+"("+", ".join(args)+")")+";"
            known={normal(f) for f in facts}
            score=sum(v for v,_ in choices)/max(1,len(choices))+5*sum(normal(v) in known for v in needs)
            score+=30*any(normal(r)==normal(goal) for r in results)
            out[call]=Apply(call,needs,score)
    return sorted(out.values(),key=lambda v:-v.score)[:12]


@dataclass
class Frame:
    post:str
    goal:str
    bind:dict
    guards:list
    scope:dict
    facts:list
    definitions:list
    laws:list
    calls:list
    induction:list
    target:object
    previous:list
    name:str


def induction_edges(t,scope,defs):
    if any(not ty for ty in scope.values()) or "self" in scope or t.kind or t.generics:
        return []
    edges=[]
    for d,env,_ in defs:
        b=p.arg(d.node,"body")
        if d.name.encode() not in b.text or len(b.text)>4000:
            continue
        try:
            metric=p.clause(d.node,"decreases")
            for name,values,_,guards in guarded_calls(b,env):
                if name.split("::")[-1]!=d.name or len(values)!=len(d.params):
                    continue
                delta=[(env[k],v) for k,v in zip(d.params,values) if v!=env[k]]
                if len(delta)!=1 or delta[0][0] not in scope or not guards:
                    continue
                key,nxt=delta[0]
                measure=rec.app.subst(metric[0],env) if metric else key
                edges.append((key,nxt,measure," && ".join("("+g+")" for g in guards)))
        except ValueError:
            continue
    return distinct(edges)[:3]


def guarded_calls(node,env,guards=()):
    if node.type in sr.BINDERS or node.type in ("match_expression","loop_expression","while_expression"):
        return
    if node.type=="block":
        env=dict(env)
        for child in node.named_children:
            while child.type=="declaration_with_attrs" and len(child.named_children)==1:
                child=child.named_children[0]
            if child.type=="let_declaration":
                rhs=p.arg(child,"value")
                key=p.arg(child,"pattern")
                if key is None or rhs is None or key.type!="identifier":
                    return
                yield from guarded_calls(rhs,env,guards)
                env[fs.text(key)]=rec.app.subst(rhs,env)
            else:
                yield from guarded_calls(child,env,guards)
        return
    if node.type=="if_expression":
        cond=rec.app.subst(p.arg(node,"condition"),env)
        yield from guarded_calls(p.arg(node,"consequence"),env,(*guards,cond))
        other=p.arg(node,"alternative")
        if other is not None:
            yield from guarded_calls(other,env,(*guards,"!("+cond+")"))
        return
    hit=rec.induction.spec_application(node)
    if hit:
        name,args,method=hit
        yield name,[rec.app.subst(x,env) for x in args],method,guards
    for child in node.named_children:
        yield from guarded_calls(child,env,guards)


def frames(cat,t):
    if not t or t.mode!="proof" or t.result:
        return []
    cat=j.visible_transport.Catalog(cat)
    source=[fs.text(n) for n in j.clauses(t,"requires")]
    posts=j.clauses(t,"ensures")
    result=[]
    for i,n in enumerate(posts):
        post=formula(n)
        bind,guards,goal=quant(post)
        defs=reachable(cat,t,[goal,*guards,*source])
        for d,env,_ in defs:
            for k,v in env.items():
                if v in bind and not bind[v] and d.params[k]:
                    bind[v]=d.params[k]
        scope={**t.params,**bind}
        facts=distinct([*guards,*source])
        laws=proof_defs(cat,t,goal,facts)
        calls=ground(cat,t,scope,goal,facts,defs,laws)
        name="local_clause_"+str(i)
        while name in cat.byname or name in scope:
            name+="_"
        result.append(Frame(post,goal,bind,guards,scope,facts,defs,laws,calls,induction_edges(t,scope,defs),t,
                            [f.post for f in result if not (words(f.post)&t.params.keys())],name))
    return result


def induction(f,edge,inner,available):
    var,nxt,measure,guard=edge
    args=list(f.scope)
    given=[*f.facts,*[v for v in f.previous if v in available]]
    rec_req=[rec.app.subst(fs.node(v),{var:nxt}) for v in f.facts if var in words(v)]
    cond=" && ".join("("+c+")" for c in [guard,*rec_req])
    invoke=f.name+"("+", ".join(nxt if a==var else a for a in args)+");"
    params=", ".join(a+": "+f.scope[a] for a in args)
    return ("proof fn "+f.name+"("+params+")\n"+(" requires "+", ".join(given)+",\n" if given else "")+
            " ensures "+f.goal+",\n decreases "+measure+"\n{\nif "+cond+" { "+invoke+" }\n"+inner+"\n}\n"+
            wrap(f.bind,f.guards,f.goal,f.name+"("+", ".join(args)+");"))


def header(d):
    decl=p.header(d)
    return " ".join(decl.split()).rstrip(",")


def card(f,anchor=None):
    if anchor:
        remaining=[v for v in anchor.needs if normal(v) not in {normal(h) for h in f.facts}]
        if not remaining:
            return None
        obligation=max(remaining,key=lambda v:(v.startswith("forall"),len(v)))
        bind,guards,goal=quant(obligation)
        scope={**f.scope,**bind}
        facts=distinct([*guards,*f.facts])
    else:
        obligation,goal,scope,facts=f.post,f.goal,f.scope,f.facts
    lines=["Fill a local Verus proof block. Supply only ghost statements inside one rust code fence. The program handles the enclosing function, quantifier introduction and final assembly. Propose assertions, a witness, or visible lemma instances that establish the stated goal.",
           "In scope: "+", ".join(k+(": "+v if v else "") for k,v in scope.items()),"Local goal: "+goal]
    if anchor:
        lines.append("Consumer after this obligation: "+anchor.call)
    if f.induction and not anchor:
        k,nxt,_,g=f.induction[0]
        lines.append("The program can supply the induction hypothesis "+rec.app.subst(fs.node(f.goal),{k:nxt})+
                     " when "+g+" and its premises hold. Prove the remaining local step.")
    if f.previous:
        lines.append("Earlier clauses in this function: "+"; ".join(f.previous)[:650])
    def relevance(text):
        return len(words(text)&words(goal)) + 2*len(words(text)&scope.keys())
    for v in sorted(facts,key=lambda x:-relevance(x))[:8]:
        if len(v)<700:
            lines.append("Given "+v)
    for d,pn in f.laws[:4]:
        h=header(d)
        if len(h)<=870:
            lines.append("Available "+(d.owner+"::" if d.owner else "")+h)
    scored=[]
    vocabulary=words(" ".join([goal,*facts,anchor.call if anchor else ""]))
    for d,env,depth in f.definitions:
        b=p.arg(d.node,"body")
        if b is None or b"unimplemented!" in b.text or len(b.text)>1900:
            continue
        h=header(d)
        # Retain the original spec's argument names, not target-specific names baked into the rule.
        text=(d.owner+"::" if d.owner else "")+h+" "+fs.text(b)
        scored.append((int(d.name in vocabulary)*3+len(words(text)&scope.keys())-depth,text))
    for _,v in sorted(scored,key=lambda a:-a[0]):
        if v not in lines and sum(map(len,lines))+len(v)<=5400:
            lines.append(v)
    return "\n".join(lines),obligation


def pieces(response):
    if not isinstance(response,str):
        return []
    fence=chr(96)*3
    blocks=re.findall(fence+r"(?:rust|verus)?[ \t]*\r?\n(.*?)"+fence,response,re.S|re.I) or [response]
    result=[]
    for block in blocks[:3]:
        if len(block)>6000 or re.search(r"\b(?:admit|assume|axiom|external_body|unsafe|unimplemented|return|fn|ensures|requires|decreases)\b",block):
            continue
        prefix=b"verus! { proof fn site() "
        body=("{"+block+"}").encode()
        tree=p.rep.syntax().parse(prefix+body+b" }").root_node
        fns=[n for n in p.rep.walk(tree) if n.type=="function_item"]
        if tree.has_error or len(fns)!=1 or p.arg(fns[0],"body").text!=body:
            continue
        stmts=[n.text.decode() for n in lib.children(p.arg(fns[0],"body")) if n.text.strip() not in (b"",b";")]
        if stmts:
            result.extend(["\n".join(stmts),*stmts])
    return distinct(result)[:9]


def options(f,local,anchored,available):
    basic=wrap(f.bind,f.guards,f.goal,"")
    static=[basic]
    guided=[]
    for call in f.calls:
        static.append(wrap(f.bind,f.guards,f.goal,call.call))
        needs=[v for v in call.needs if v.startswith("forall")]
        for need in needs[:2]:
            b,g,h=quant(need)
            static.append(wrap(f.bind,f.guards,f.goal,wrap(b,g,h,"")+"\n"+call.call))
    for edge in f.induction:
        static.insert(0,induction(f,edge,"",available))
    for x in local:
        for edge in f.induction:
            guided.append(induction(f,edge,x,available))
        guided.append(wrap(f.bind,f.guards,f.goal,x))
        for a in f.calls[:2]:
            guided.append(wrap(f.bind,f.guards,f.goal,x+"\n"+a.call))
    for call,obligation,proof in anchored:
        b,g,h=quant(obligation)
        for x in proof:
            middle=wrap(b,g,h,x)
            guided.append(wrap(f.bind,f.guards,f.goal,middle+"\n"+call.call))
    return distinct(static),distinct(guided)
