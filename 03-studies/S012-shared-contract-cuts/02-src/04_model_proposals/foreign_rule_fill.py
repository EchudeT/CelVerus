"""Fill a locally written instance of a foreign statement shape using scoped contract calls."""
from itertools import product
import re

import local_rule_space as lib
import proof_shapes as shapes

p,fs,j,sr=lib.p,lib.fs,lib.j,lib.sr


def menu(fold):
    rows=[r for r in fold["shapes"] if r["size"]<=3]
    # One commonly reused pattern per leading constructor before its next variant.
    bins={}
    for r in rows:
        op=re.match(r"\w+",r["shape"])[0]
        bins.setdefault(op,[]).append(r["shape"])
    return [v[i] for i in range(3) for v in bins.values() if i<len(v)][:14]


def matched_lemmas(site,index,cat,target):
    direct=[]
    for hit in index.instances(site.goal,site.facts,site.scope):
        n=fs.node(hit.call.rstrip(";"))
        if n is None:
            continue
        path,_=p.call(n)
        base=path.split("::<")[0].split("::")[-1]
        ds=[d for d in cat.byname.get(base,()) if d is not target and not d.library and
            d.mode=="proof" and cat.call_owner(d,target)==path and "self" not in d.params]
        if len(ds)==1:
            d=ds[0]
            posts=[fs.text(n) for n in j.clauses(d,"ensures")]
            if posts:
                post=max(posts,key=lambda v:len(set(lib.WORD.findall(v)) & set(lib.WORD.findall(site.goal))))
                direct.append(dict(path=path,formal=list(d.params),types=d.params,goal=post))
    combined={}
    for d in [*direct,*site.lemmas]:
        combined.setdefault(d["path"],d)
    site.lemmas=list(combined.values())[:3]


def prompt(site, shapes_menu, cat):
    lines=["Write ONE local Verus proof rule, at most 3 statements. Reply JSON with key code (Verus statements, no enclosing block). Use one of these shapes: "
           +", ".join(shapes_menu)+". 'call' is a visible proof lemma. Use _ for an unknown argument, or auto_use(); for automatic lemma matching. 'solver' is assert(...) by(bit_vector) or by(nonlinear_arith). 'forall' is assert forall |x: T| ... by {...}.",
           "Goal: "+site.goal,"Scope: "+", ".join(k+": "+v for k,v in site.scope.items())]
    lines.extend("Given: "+v for v in site.facts[:3])
    for d in site.lemmas:
        path=d["path"].split("::<")[0].split("::")[-1]
        ds=[v for v in cat.byname.get(path,()) if v.mode=="proof" and list(v.params)==d["formal"]]
        req=[] if len(ds)!=1 else [fs.text(n) for n in j.clauses(ds[0],"requires")]
        caption=d["path"]+"("+", ".join(k+": "+v for k,v in d["types"].items())+")"
        if req and len(req[0])<=220:
            caption+=" requires "+req[0]
        caption+=" ensures "+d["goal"]
        if len("\n".join([*lines,caption]))<=2600:
            lines.append(caption)
    for d in site.definitions:
        if len("\n".join([*lines,d]))<=2800:
            lines.append(d)
    return "\n".join(lines)


def parse(raw):
    if not isinstance(raw,str) or len(raw)>1000 or re.search(
        r'#|//|/\*|\b(?:unsafe|admit|assume|external_body|axiom|panic|return|fn|unimplemented|exec|reveal|broadcast)\b',raw.replace("#[trigger]","")
    ):
        return None
    prefix=b"verus! { proof fn sketch() "
    body=b"{"+raw.encode()+b"}"
    tree=p.rep.syntax().parse(prefix+body+b" }").root_node
    funcs=[n for n in p.rep.walk(tree) if n.type=="function_item"]
    if tree.has_error or len(funcs)!=1:
        return None
    n=p.arg(funcs[0],"body")
    if n is None or n.text!=body or any(c.type in ("macro_invocation","attribute_item","unsafe_block") for c in p.rep.walk(n)):
        return None
    return n


def callnames(d):
    path=d["path"]
    return {path,path.split("::<")[0],path.split("::<")[0].split("::")[-1]}


def edits(block,site,index):
    """Enumerate whole call replacements, including bindings introduced inside model-written scopes."""
    found=[]
    def visit(n,scope,facts,goal):
        if n.type=="block":
            scope=dict(scope)
            facts=list(facts)
            for stmt in lib.children(n):
                v=stmt
                while v.type in ("expression_statement","declaration_with_attrs") and len(lib.children(v))==1:
                    v=lib.children(v)[0]
                if v.type=="let_declaration":
                    rhs=p.arg(v,"value")
                    var=fs.text(p.arg(v,"pattern"))
                    if lib.pure(fs.text(rhs)) is None:
                        raise ValueError("invalid let")
                    ty=p.arg(v,"type")
                    scope[var]=fs.text(ty) if ty else ""
                else:
                    visit(v,scope,facts,goal)
                    if v.type=="assert_expression" and lib.children(v):
                        facts.append(fs.text(lib.children(v)[0]))
            return
        if n.type in ("assert_forall_expression","assert_by_block_expression","if_expression"):
            child=lib.children(n)
            if n.type=="assert_forall_expression":
                closure=child[0]
                names=sr.parameters(p.arg(closure,"parameters"))
                g=fs.text(child[-2]) if len(child)>2 else fs.text(p.arg(closure,"body"))
                extra=[fs.text(p.arg(closure,"body"))] if len(child)>2 else []
                visit(child[-1],{**scope,**names},[*facts,*extra],g)
            elif n.type=="assert_by_block_expression":
                visit(child[-1],scope,facts,fs.text(child[0]))
            else:
                cond=fs.text(p.arg(n,"condition"))
                visit(p.arg(n,"consequence"),scope,[*facts,cond],goal)
                other=p.arg(n,"alternative")
                if other is not None:
                    visit(lib.children(other)[0],scope,[*facts,"!("+cond+")"],goal)
            return
        if n.type!="call_expression":
            return
        name,args=p.call(n)
        if name=="auto_use" and not args:
            vals=[""]+[r.call.rstrip(";") for r in index.instances(goal,facts,scope)]
        else:
            d=next((d for d in site.lemmas if name in callnames(d) and len(args)==len(d["formal"])),None)
            if d is None:
                raise ValueError("unlisted proof call")
            if sum(fs.text(a)=="_" for a in args)>2:
                raise ValueError("more than two argument holes")
            domains=[]
            for arg,k in zip(args,d["formal"]):
                value=fs.text(arg)
                if value!="_":
                    if lib.pure(value) is None:
                        raise ValueError("invalid argument")
                    domains.append([value])
                else:
                    expected=d["types"][k]
                    pool=list(dict.fromkeys([*scope,*site.terms]))
                    pool.sort(key=lambda x:(scope.get(x)!=expected,x not in scope))
                    domains.append([x for x in pool if lib.schema.app.type_ok(expected,x,scope,None)][:lib.SLOT_LIMIT])
            vals=[d["path"]+"("+", ".join(a)+")" for a in product(*domains)]
        found.append((n.start_byte-block.start_byte,n.end_byte-block.start_byte,vals))
    visit(block,site.scope,site.facts,site.goal)
    return found


def expand(site,index,raw,library):
    block=parse(raw)
    if block is None:
        return []
    if len(re.findall(r"\b_\b|\bauto_use\s*\(",raw))>2:
        return []
    shape=shapes.show(shapes.project(block))
    if shape not in library:
        return []
    try:
        holes=edits(block,site,index)
    except ValueError:
        return []
    out=[]
    for combo in product(*(v for _,_,v in holes)):
        body=block.text
        for (lo,hi,_),v in reversed(list(zip(holes,combo))):
            body=body[:lo]+v.encode()+body[hi:]
        text=body[1:-1].decode().strip()
        # An SMT-only completion may leave an empty statement, which Verus accepts.
        wrapped,extra=lib.wrap(site.bind,site.guards,site.goal,text)
        row=("{\n"+wrapped+"\n}",shapes.size(shapes.project(block))+extra)
        if row not in out:
            out.append(row)
    return out
