"""Compile masked-word projections, scoped receiver calls and induction facts in model sketches."""
from itertools import islice
import re

import obligation_contracts as rel

j,p=rel.j,rel.p
HOLE=rel.lexical.HOLE


def prove(goal, solver, facts):
    premise=" && ".join("("+v+")" for v in facts)
    return "assert("+("("+premise+") ==> " if premise else "")+"("+goal+")) by("+solver+");"


def definition_closure(search,relations):
    names=set()
    for state in search.roots:
        names.update(relations.reach(state.goal))
    names.update(relations.reach(" ".join(search.evidence.givens)))
    return [d for d in search.cat.decls if not d.library and d.mode=="spec" and d.name in names]


def path(d,target):
    if d.owner:
        return d.owner.split("<")[0]+"::"+d.name
    return d.name if d.module==target.module else "crate::"+"::".join((*d.module,d.name))


def constants(search):
    out={}
    for n in p.rep.walk(rel.lexical.tree(search.raw)):
        if n.type=="const_item" and (name:=p.arg(n,"name")) is not None:
            out[name.text.decode()]=n
    return out


def word_projections(search,relations):
    defs=definition_closure(search,relations)
    decls=constants(search)
    masks=[]
    reveal=[]
    for d in defs:
        block=p.arg(d.node,"body")
        if block is None:
            continue
        if b"opaque" in d.node.parent.text[:max(0,d.node.start_byte-d.node.parent.start_byte)]:
            reveal.append("reveal("+path(d,search.target)+");")
        for n in p.rep.walk(block):
            if pair:=p.binary(n,"&"):
                right=pair[1].text.decode()
                identifiers=rel.words(re.sub(r"\d+(?:usize|u\d+)?","",right))
                if identifiers and all(v in decls or v+"!" in right for v in identifiers):
                    masks.append(right)
    masks=list(dict.fromkeys(masks))[:48]
    if not masks:
        return
    defs_text=" ".join(masks+[v.text.decode() for v in decls.values() if v.text])
    laws=[]
    for n in p.rep.walk(rel.lexical.tree(search.raw)):
        if n.type not in ("function_signature_item","function_item"):
            continue
        params=p.arg(n,"parameters")
        if params is None or params.named_children or not re.search(rb"\b(?:axiom|proof)\s+fn\b",n.text[:100]):
            continue
        posts=[v.text.decode() for v in p.clause(n,"ensures")]
        for post in posts:
            if len(post)<140 and not p.clause(n,"requires") and rel.words(post)&decls.keys()&rel.words(defs_text):
                laws.append((p.arg(n,"name").text.decode()+"();",post))
    for req in p.clause(search.target.node,"requires"):
        pair=p.binary(req,"==")
        if not pair:
            continue
        a,b=(p.binary(v,"&") for v in pair)
        if not a or not b or a[1].text!=b[1].text:
            continue
        x,y,key=a[0].text.decode(),b[0].text.decode(),a[1].text.decode()
        names=("projection_left","projection_right")
        if any(n in search.original for n in names):
            continue
        left,right=names
        base=f"({left} & ({key})) == ({right} & ({key}))"
        for with_laws in (True,False):
            premises=[v for _,v in laws[:6]] if with_laws else []
            calls=[c for c,_ in laws[:6]] if with_laws else []
            lines=[*calls,*reveal,f"let {left} = {x};",f"let {right} = {y};","assert("+base+");"]
            links=[]
            for mask in masks:
                # Exec constants may export a spec alias through their own ensures clause.
                exp=mask
                if mask in decls:
                    for post in p.clause(decls[mask],"ensures"):
                        eq=p.binary(post,"==")
                        if eq and eq[0].text.decode()==mask:
                            exp=eq[1].text.decode()
                            break
                goal=f"({left} & ({exp})) == ({right} & ({exp}))"
                lines.append(prove(goal,"bit_vector",[base,*premises]))
                if exp!=mask:
                    links.append(f"assert(({left} & {mask}) == ({right} & {mask}));")
            yield rel.Plan("\n".join(dict.fromkeys([*lines,*links])))


def induction(search,plan,relations):
    target=search.target
    raw=("verus! { proof fn body() {\n"+plan.body+"\n} }").encode()
    tree=rel.lexical.tree(raw)
    positions=[]
    for n in p.rep.walk(tree):
        if n.type!="call_expression" or n.parent.type!="expression_statement":
            continue
        name,args=p.call(n)
        if name.split(".")[-1].split("::")[-1]!=target.name or len(args)!=len(target.params):
            continue
        env={k:v.text.decode() for k,v in zip(target.params,args)}
        posts=[j.fs.replace(v,env) for v in p.clause(target.node,"ensures")]
        positions.append((n.parent.end_byte,posts))
    if not positions:
        return
    defs=definition_closure(search,relations)
    reveals=["reveal_with_fuel("+path(d,target)+", 2);" for d in defs if p.clause(d.node,"decreases")]
    inner=raw
    for pos,posts in reversed(positions):
        text="\n"+"\n".join("assert("+v+");" for v in posts)
        inner=inner[:pos]+text.encode()+inner[pos:]
    body=inner[len(b"verus! { proof fn body() {\n"):-4].decode()
    for pre in dict.fromkeys(["\n".join(reveals),""]):
        yield rel.Plan(pre+"\n"+body,plan.measure,plan.helper)
        if pre:
            yield rel.Plan(pre+"\n"+plan.body,plan.measure,plan.helper)


def lexical_calls(search,relations,plan):
    if not plan.body.strip():
        return
    root=search.roots[0]
    corpus=plan.body+" "+" ".join(search.evidence.givens)
    # Receiver expressions come from model-written statements in this lexical block.
    # A repository receiver contract is connected by a shared observer in its pre/post.
    template="verus! { proof fn body() {\n"
    src=(template+plan.body+"\n} }").encode()
    tree=rel.lexical.tree(src)
    for n in p.rep.walk(tree):
        is_assert=n.type in ("assert_expression","assert_by_block_expression","assert_forall_expression")
        marker=n.type=="block_comment" and n.text==HOLE.encode()
        if not is_assert and not marker:
            continue
        state=n.text.decode() if is_assert else root.goal
        rules,_=relations.slice(state," ".join(search.evidence.givens),corpus,"")
        labels={v.split(" | ")[0] for v in rules}
        options=[]
        for d in search.cat.decls:
            if d.library or d.mode!="proof" or tuple(d.params)!=("self",) or d is search.target:
                continue
            if not any(v.split("::")[-1]==d.name for v in labels):
                continue
            observers=set()
            for v in [*p.clause(d.node,"requires"),*p.clause(d.node,"ensures")]:
                observers.update(rel.symbols(v.text.decode()))
            for m in p.rep.walk(tree):
                if m.type!="call_expression":
                    continue
                head=p.arg(m,"function")
                if head is None or head.type!="field_expression":
                    continue
                name=p.arg(head,"field").text.decode()
                if name in observers:
                    receiver=p.arg(head,"value").text.decode()
                    if len(receiver)<250:
                        options.append(receiver+"."+d.name+"();")
        for stmt in islice(dict.fromkeys(options),4):
            pos=n.start_byte-len(template.encode())
            data=plan.body.encode()
            body=(data[:pos]+stmt.encode()+b"\n"+data[pos:]).decode()
            yield rel.Plan(body,plan.measure,plan.helper)
