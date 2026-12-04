"""Specialize higher-order contracts and transition matches at a masked caller."""
import re

import contract_cover as cover

cut, p, rel = cover.cut, cover.p, cover.rel


def parts(n):
    return [c for c in n.named_children if c.type not in ("line_comment","block_comment","attribute_item")]


def simple(d):
    body=p.arg(d.node,"body")
    if body is None or len(parts(body))!=1:
        return None
    n=parts(body)[0]
    if n.type=="expression_statement" and len(parts(n))==1:
        n=parts(n)[0]
    return p.unwrap(n)


def name_of(node):
    fn=p.arg(node,"function")
    return fn.text.decode().split("::")[-1] if fn is not None else ""


def decl_for(search,node,mode,owner=None):
    name=name_of(node)
    candidates=[d for d in search.cat.byname.get(name,()) if d.mode==mode and not d.library
                and d is not search.target and len(d.params)==len(p.arg(node,"arguments").named_children)]
    fn=p.arg(node,"function").text.decode()
    if "::" in fn:
        scope=fn.rsplit("::",1)[0].removeprefix("crate::")
        matched=[d for d in candidates if "::".join(d.module)==scope or d.owner.split("<")[0]==scope.split("::")[-1]]
        if matched:
            candidates=matched
    if owner is not None and len(candidates)>1:
        candidates=[d for d in candidates if d.module==owner.module]
    return candidates[0] if len(candidates)==1 else None


def cover_plans(search,pool,constants):
    needed=rel.words(" ".join(cover.texts(search.target.node,"requires"))+" "+
                     " ".join(a for _,args in pool for a in args))
    facts="\n".join(f"assert({k} == {n}) by (compute);" for k,n in constants.items() if k in needed)
    for _,plan in cover.compile_cover(search,pool,constants):
        if facts:
            yield "ground_cover",rel.Plan(facts+"\n"+plan.body)


def substitute(node,env):
    return rel.j.fs.replace(node,env) if env else node.text.decode()


def expand(search,node,env,owner,budget):
    """Inline only single-expression specs. Bound parameter names shadow the enclosing substitution."""
    if budget<=0:
        return substitute(node,env)
    if node.type=="identifier" and node.text.decode() in env:
        return "("+env[node.text.decode()]+")"
    if node.type=="closure_expression":
        params=p.arg(node,"parameters")
        body=p.arg(node,"body")
        if not params or not body:
            return substitute(node,env)
        bound={q.text.decode().split(":")[0].strip() for q in parts(params)}
        inner={k:v for k,v in env.items() if k not in bound}
        return params.text.decode()+" "+expand(search,body,inner,owner,budget-1)
    if node.type=="call_expression":
        name=name_of(node)
        actuals=[expand(search,q,env,owner,1) for q in p.arg(node,"arguments").named_children]
        if name in env:
            replacement=rel.j.fs.parse_formula(env[name])
            if replacement is not None:
                replacement=p.unwrap(replacement)
                if replacement.type=="closure_expression":
                    pars=[q.text.decode().split(":")[0].strip() for q in parts(p.arg(replacement,"parameters"))]
                    if len(pars)==len(actuals):
                        return substitute(p.arg(replacement,"body"),dict(zip(pars,actuals)))
        d=decl_for(search,node,"spec",owner)
        if d and (leaf:=simple(d)) is not None and budget>1 and not d.owner and not d.params and leaf.type=="call_expression":
            return expand(search,leaf,{},d,budget-1)
    edits=[]
    for child in parts(node):
        # The grammar identifies method names and type names separately from value identifiers.
        text=expand(search,child,env,owner,budget-1)
        if text!=child.text.decode():
            edits.append((child.start_byte-node.start_byte,child.end_byte-node.start_byte,text.encode()))
    raw=node.text
    for i,j,new in reversed(edits):
        raw=raw[:i]+new+raw[j:]
    out=raw.decode()
    return re.sub(r"\bSelf::",owner.owner.split("<")[0]+"::",out) if owner and owner.owner else out


def closures(search,goal,fname,bind_ty):
    seen=set()
    frontier=[(n,{},search.target) for n in p.rep.walk(goal) if n.type=="call_expression"]
    for _ in range(5):
        nxt=[]
        for n,env,owner in frontier:
            if name_of(n)==fname:
                for v in p.arg(n,"arguments").named_children:
                    if v.type=="closure_expression":
                        code=expand(search,v,env,owner,16)
                        param=p.arg(v,"parameters").text.decode().strip("| ")
                        if len(param.split(","))==1 and ":" in param:
                            typ=param.split(":",1)[1].strip()
                            if re.fullmatch(r"[A-Z]\w*",typ):
                                code=re.sub(r"\b"+re.escape(typ)+r"\b",bind_ty,code)
                        yield code
            d=decl_for(search,n,"spec",owner)
            if not d or id(d) in seen:
                continue
            seen.add(id(d))
            leaf=simple(d)
            if leaf is None:
                continue
            xs=[expand(search,v,env,owner,3) for v in p.arg(n,"arguments").named_children]
            e=dict(zip(d.params,xs))
            nxt.extend((v,e,d) for v in p.rep.walk(leaf) if v.type=="call_expression")
        frontier=nxt


def higher_order(search,answers):
    for answer in answers:
        fields=rel.lexical.edits(answer,search.target)
        body=next((fields[k] for k in ("plan","rust","step") if fields.get(k)),"").replace("/*?*/","")
        if "|" not in body:
            continue
        src,root=cut.graft.parse_plan(rel.Plan(body))
        if root is None or root.has_error:
            continue
        for stmt in parts(root):
            call=stmt.named_children[0] if stmt.type=="expression_statement" and stmt.named_children else stmt
            if call.type!="call_expression":
                continue
            d=decl_for(search,call,"proof")
            if not d:
                continue
            args=list(p.arg(call,"arguments").named_children)
            for arg,formal in zip(args,d.params):
                if arg.type!="closure_expression" or "spec_fn" not in d.params[formal]:
                    continue
                params=p.arg(arg,"parameters").text.decode()
                ty=re.fullmatch(r"\|\s*\w+\s*:\s*([\w:]+)\s*\|",params)
                if not ty:
                    continue
                for post in p.clause(d.node,"ensures"):
                    heads=[name_of(q) for q in p.rep.walk(post) if q.type=="call_expression" and
                           any(v.text.decode()==formal for v in p.arg(q,"arguments").named_children)]
                    for head in heads:
                        for goal in p.clause(search.target.node,"ensures"):
                            for expr in closures(search,goal,head,ty[1]):
                                original=arg.text.decode()
                                equality="assert(("+original+") =~= ("+expr+"));"
                                front=src[root.start_byte+1:stmt.start_byte].decode()
                                tail=src[stmt.start_byte:root.end_byte-1].decode()
                                yield "closure_transport",rel.Plan(front+tail+"\n"+equality)
                                yield "closure_specialize",rel.Plan(front+equality+"\n"+tail.replace(original,expr,1))


def case_plans(search):
    broadcasts=[]
    for d in search.cat.decls:
        if d.library or d is search.target or d.mode!="proof" or b"broadcast" not in d.node.text[:100].split(b"fn")[0]:
            continue
        path=search.cat.call_owner(d,search.target)
        if path:
            broadcasts.append("broadcast use "+path+";")
    for pre in p.clause(search.target.node,"requires"):
        for call in (q for q in p.rep.walk(pre) if q.type=="call_expression"):
            d=decl_for(search,call,"spec")
            m=simple(d) if d else None
            if m is None or m.type!="match_expression":
                continue
            args=dict(zip(d.params,[v.text.decode() for v in p.arg(call,"arguments").named_children]))
            var=p.arg(m,"value").text.decode()
            actual=args.get(var)
            if actual not in search.target.params:
                continue
            typ=search.target.params[actual]
            arms=[]
            for arm in parts(p.arg(m,"body")):
                pat=p.arg(arm,"pattern")
                if pat is None:
                    break
                pattern=re.sub(r"(?<!\w)"+re.escape(typ.split("::")[-1])+r"::",typ+"::",pat.text.decode())
                arms.append(pattern+" => {},")
            else:
                if 2<=len(arms)<=72:
                    match="match "+actual+" {\n"+"\n".join(arms)+"\n}"
                    if broadcasts:
                        yield "case_broadcast",rel.Plan("\n".join([*broadcasts[:12],match]))
                    yield "case_split",rel.Plan(match)
