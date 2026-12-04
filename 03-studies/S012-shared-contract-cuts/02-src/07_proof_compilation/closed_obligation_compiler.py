"""Discharge contract-shaped and quantified word obligations at the end of search."""
from itertools import permutations
import re

import interface_specialization as core

p,rel=core.p,core.rel


def normalized(node,env):
    node=p.unwrap(node)
    if node.type=="identifier" or node.type=="self":
        return env.get(node.text.decode(),node.text.decode())
    if node.type=="binary_expression" and p.arg(node,"operator").text in (b"==",b"=~=",b"==="):
        a=normalized(p.arg(node,"left"),env)
        b=normalized(p.arg(node,"right"),env)
        return "("+",".join(sorted((a,b)))+")"+p.arg(node,"operator").text.decode()
    if node.child_count==0:
        return node.text.decode()
    return "".join(normalized(c,env) for c in node.children if c.type not in (
        "attribute_item","line_comment","block_comment","trigger_attribute"))


def exact_rules(search):
    targets=p.clause(search.target.node,"ensures")
    symbols=set().union(*(rel.symbols(x.text.decode()) for x in targets))
    goals={normalized(x,{}) for x in targets}
    facts={normalized(x,{}) for x in p.clause(search.target.node,"requires")}
    args=search.target.params
    matches=[]
    for d in search.cat.decls:
        if d is search.target or d.mode!="proof" or len(d.params)>3 or len(d.params)>len(args):
            continue
        posts=p.clause(d.node,"ensures")
        if not posts or not any(symbols & rel.symbols(n.text.decode()) for n in posts):
            continue
        for vals in permutations(args,len(d.params)):
            env=dict(zip(d.params,vals))
            if "self" in env and args[env["self"]].split("<")[0].split("::")[-1]!=d.owner.split("<")[0]:
                continue
            if not any(normalized(post,env) in goals for post in posts):
                continue
            if "self" in env:
                call=env["self"]+"."+d.name+"("+", ".join(env[k] for k in d.params if k!="self")+");"
            else:
                path=search.cat.call_owner(d,search.target)
                if not path:
                    continue
                call=path+"("+", ".join(vals)+");"
            missing=sum(normalized(v,env) not in facts for v in p.clause(d.node,"requires"))
            matches.append((missing,len(call),call))
    ranked=list(dict.fromkeys(v[-1] for v in sorted(matches)))[:8]
    for c in ranked:
        yield "exact_contract",rel.Plan(c)
    if len(ranked)>1:
        yield "exact_contracts",rel.Plan("\n".join(ranked))


def lower(search,node,env,reveals,depth):
    if depth<1:
        raise ValueError("expansion limit")
    if node.type in ("identifier","self"):
        return env.get(node.text.decode(),node.text.decode())
    if node.type=="call_expression":
        d=core.decl_for(search,node,"spec")
        body=core.simple(d) if d else None
        if body is not None:
            args=[lower(search,v,env,reveals,depth-1) for v in p.arg(node,"arguments").named_children]
            path=search.cat.call_owner(d,search.target)
            if path:
                reveals.add(path)
                return "("+lower(search,body,dict(zip(d.params,["("+v+")" for v in args])),reveals,depth-1)+")"
    raw=node.text
    for child in reversed(core.parts(node)):
        new=lower(search,child,env,reveals,depth-1).encode()
        raw=raw[:child.start_byte-node.start_byte]+new+raw[child.end_byte-node.start_byte:]
        if len(raw)>8000:
            raise ValueError("term limit")
    return raw.decode()


def comparisons(node):
    node=p.unwrap(node)
    if pair:=p.binary(node,"&&"):
        return [*comparisons(pair[0]),*comparisons(pair[1])]
    if node.type=="binary_expression" and p.arg(node,"operator").text in (b"<",b"<=",b">",b">="):
        left=p.unwrap(p.arg(node,"left"))
        if left.type=="binary_expression" and p.arg(left,"operator").text in (b"<",b"<=",b">",b">="):
            return [*comparisons(left),p.arg(left,"right").text.decode()+" "+p.arg(node,"operator").text.decode()
                    +" "+p.arg(node,"right").text.decode()]
    return [node.text.decode()]


def quantifiers(node,env):
    node=p.unwrap(node)
    if node.type=="block":
        children=core.parts(node)
        env=dict(env)
        for n in children[:-1]:
            if n.type=="declaration_with_attrs":
                n=core.parts(n)[-1]
            if n.type!="let_declaration" or p.arg(n,"pattern").type!="identifier":
                return
            env[p.arg(n,"pattern").text.decode()]="("+core.substitute(p.arg(n,"value"),env)+")"
        if children:
            yield from quantifiers(children[-1],env)
    elif node.type=="big_and_expression":
        for n in core.parts(node):
            yield from quantifiers(n,env)
    elif node.type=="quantifier_expression" and node.text.lstrip().startswith(b"forall"):
        yield node,env


def word_obligations(search):
    goals=p.clause(search.target.node,"ensures")
    if not any(b"forall" in g.text for g in goals):
        return
    pres=p.clause(search.target.node,"requires")
    reveals=set()
    steps=[]
    for goal in goals:
        for q,env in quantifiers(goal,{}):
            ps=next((v for v in q.named_children if v.type=="closure_parameters"),None)
            if ps is None or not re.search(r"\b(?:usize|isize|[ui](?:8|16|32|64|128))\b",ps.text.decode()):
                continue
            body=p.arg(q,"body")
            pair=p.binary(body,"==>")
            target=pair[1] if pair else body
            try:
                leaf=lower(search,target,env,reveals,20)
            except ValueError:
                continue
            if not re.search(r"<<|>>|(?<!&)&(?!&)|(?<!\|)\|(?!\|)|\^",leaf):
                continue
            ts=core.substitute(target,env)
            guard=core.substitute(pair[0],env) if pair else None
            conditions=[v for n in pres for v in comparisons(n)]
            if pair:
                conditions+=comparisons(pair[0])
            conditions=[re.sub(r"\b\w+\b",lambda m:env.get(m[0],m[0]),v) for v in conditions]
            req=" requires "+", ".join(conditions) if conditions else ""
            stmt="assert forall "+ps.text.decode()+" "+((guard+" implies ") if guard else "")+ts
            steps.append(stmt+" by {\nassert("+leaf+") by (bit_vector)"+req+";\n}")
    if steps:
        yield "quantified_word",rel.Plan("\n".join(["reveal("+path+");" for path in sorted(reveals)]+steps))
