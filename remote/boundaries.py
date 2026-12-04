"""Generate scalar boundary claims and simplify calls implicated by crate diagnostics."""
import re
from induction_frames import ind, j, p


def claims(guard,decl):
    # A guard must be a comparison of a single named numeric input or one sequence length.
    pattern=r"[A-Za-z_]\w*(?:\.len\(\))?"
    scalars=list(dict.fromkeys(re.findall(pattern,guard)))
    if len(scalars)!=1 or re.sub(pattern+r"|\d+|\s+|[()<>!=]","",guard):
        return []
    x=scalars[0]
    ty=decl.params.get(x.removesuffix(".len()"),"")
    if not (x.endswith(".len()") and ty.startswith("Seq<") or
            not x.endswith(".len()") and re.fullmatch(r"(?:int|nat|[ui](?:8|16|32|64|128|size))",ty)):
        return []
    bounds=[int(k) for k in re.findall(r"\b\d+\b",guard)]
    values=list(dict.fromkeys(v+t for t in (0,1,-1) for v in bounds if v+t>=0 or ty=="int"))
    return [f"!({guard}) ==> {x} == {v}" for v in values[:6]]


def patches(body,decl,target,cat):
    prefix=b"proof fn sample() "
    raw=body.encode()
    root=p.rep.syntax().parse(prefix+raw).root_node
    replacements=[]
    specs=[]
    posts=j.clauses(decl,"ensures")
    for post in posts:
        for n in j.subterms(post):
            app=ind.spec_application(n)
            if app and app[0].startswith("Self::") and decl.owner==target.owner:
                text="reveal("+target.owner+"::"+app[0][6:]+");"
                if text not in specs:
                    specs.append(text)
    for node in p.rep.walk(root):
        if node.type!="expression_statement" or not node.named_children:
            continue
        app=ind.spec_application(node.named_children[0])
        if not app or app[0] not in (decl.name,"Self::"+decl.name) or len(app[1])!=len(decl.params):
            continue
        env=dict(zip(decl.params,map(j.fs.text,app[1])))
        goals=[j.fs.replace(post,env) for post in posts]
        bounds=(node.start_byte-len(prefix),node.end_byte-len(prefix))
        replacements.append((bounds,["","\n".join(specs),"\n".join([*specs,*("assert("+g+");" for g in goals)])]))
    if replacements:
        for i in range(3):
            buf=raw
            for (lo,hi),choices in reversed(replacements):
                buf=buf[:lo]+choices[i].encode()+buf[hi:]
            yield buf.decode()
