"""Lift a spec recurrence into a proof call, preserving the necessary guards and lets."""
import re
from itertools import islice

import guarded_induction as ind
from repository_derivation import join

j=join.j
p=ind.p


def walk_edges(node, path=()):
    if node.type in ind.sr.BINDERS | {"match_expression","for_expression","while_expression"}:
        return
    if node.type=="block":
        for child in node.named_children:
            if child.type=="declaration_with_attrs":
                child=child.named_children[-1]
            if child.type=="let_declaration":
                var=p.arg(child,"pattern")
                val=p.arg(child,"value")
                if var is None or val is None or var.type!="identifier":
                    return
                path=(*path,("let",j.fs.text(var),val))
            else:
                yield from walk_edges(child,path)
        return
    if node.type=="if_expression":
        cond=p.arg(node,"condition")
        if cond.type=="let_condition":
            return
        yield from walk_edges(p.arg(node,"consequence"),(*path,("if","",cond)))
        alt=p.arg(node,"alternative")
        if alt is not None:
            yield from walk_edges(alt,(*path,("else","",cond)))
        return
    app=ind.spec_application(node)
    if app:
        yield app,path
    for child in node.named_children:
        yield from walk_edges(child,path)


def call(d, values):
    name=d.name if "self" in d.params or not d.owner else "Self::"+d.name
    if d.generics:
        name+="::<"+", ".join(d.generics)+">"
    return ind.branch.call_text(name,d.params,values)


def sliced_edges(cat,d,posts):
    for root in posts:
        for n in j.subterms(root):
            app=ind.spec_application(n)
            if not app:
                continue
            name,args,method=app
            if name.startswith("Self::"):
                ds=[x for x in cat.byname.get(name[6:],()) if x.mode=="spec" and
                    x.owner==d.owner and x.module==d.module and len(x.params)==len(args)]
                spec=ds[0] if len(ds)==1 else None
            else:
                spec=ind.resolve(cat,d,name,len(args),method)
            if not spec or spec.library:
                continue
            body=p.arg(spec.node,"body")
            if body is None or len(body.text)>4800:
                continue
            actual=[j.fs.text(arg) for arg in args]
            env=dict(zip(spec.params,actual))
            for (callee,values,is_method),path in walk_edges(body):
                if callee not in (spec.name,"Self::"+spec.name) or is_method!=method or len(values)!=len(args):
                    continue
                if any(k in d.params or k in env for kind,k,_ in path if kind=="let"):
                    continue
                mapped={k:k for k in d.params}
                for old,val in zip(actual,values):
                    new=j.fs.replace(val,env)
                    if new!=old:
                        if old not in d.params or actual.count(old)!=1:
                            break
                        mapped[old]=new
                else:
                    if all(v==k for k,v in mapped.items()):
                        continue
                    code=call(d,mapped)
                    for kind,var,expr in reversed(path):
                        text=j.fs.replace(expr,env)
                        if kind=="let":
                            if re.search(r"\b"+re.escape(var)+r"\b",code):
                                code="let "+var+" = "+text+";\n"+code
                        else:
                            guard=text if kind=="if" else "!("+text+")"
                            code="if "+guard+" {\n"+code+"\n}"
                    yield code


def standard_edges(d,metric):
    for param,ty in d.params.items():
        if re.sub(r"\s","",metric)==param+".len()" and ty.startswith("Seq<"):
            for method in ("drop_last","drop_first"):
                env={k:(param+"."+method+"()" if k==param else k) for k in d.params}
                yield "if "+param+".len() > 0 {\n"+call(d,env)+"\n}"
        if metric.strip()==param and ty in ("nat","int","usize","u64","u32"):
            env={k:("("+param+" - 1) as "+ty if k==param else k) for k in d.params}
            yield "if "+param+" > 0 {\n"+call(d,env)+"\n}"


def quantifier_frames(posts):
    result=[]
    for n in posts:
        if n.type!="quantifier_expression" or not n.text.lstrip().startswith(b"forall"):
            continue
        body=p.arg(n,"body")
        if body is None:
            continue
        header=n.text[:body.start_byte-n.start_byte].decode().strip()
        pair=p.binary(body,"==>")
        claim=(j.fs.text(pair[0])+" implies "+j.fs.text(pair[1])) if pair else j.fs.text(body)
        result.append("assert "+header+" "+claim+" by {\n};")
    return "\n".join(result)


def frames(cat,d):
    posts=join.atoms(j.clauses(d,"ensures"))
    quantified=quantifier_frames(posts)
    metrics=j.clauses(d,"decreases")
    edges=[]
    if metrics:
        edges=list(islice(dict.fromkeys(sliced_edges(cat,d,posts)),3))
        edges.extend(standard_edges(d,j.fs.text(metrics[0])))
    result=[]
    for edge in dict.fromkeys(edges):
        if quantified:
            result.append(("recursion_and_binder",edge+"\n"+quantified))
        result.append(("recursion",edge))
    if quantified:
        result.append(("binder",quantified))
    return result
