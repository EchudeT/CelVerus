"""Prove the local guarantee of an argument hole before requesting a witness."""
import json
import re

import contract_argument_holes as partial

j = partial.j


def probe(raw,target,m,with_call):
    fresh="contract_witness"
    while fresh.encode() in raw:
        fresh+="_"
    env={**m.bound,m.hole:fresh}
    cond=[*m.scope.guards,*(j.fs.replace(n,env) for n in j.clauses(m.decl,"requires"))]
    ty=m.decl.params[m.hole]
    if ty=="Self":
        ty=m.decl.owner
    call=j.ct.induction.branch.call_text(m.decl.name if "self" in m.decl.params else m.path,m.decl.params,env)
    # Function inputs are universally quantified without requiring SMT trigger inference.
    # Keep inferred-type local quantifiers in their lexical scope.
    label=fresh+"_goal"
    helper_name=fresh+"_check"
    types=[(k,t) for k,t in m.scope.bind if t]+[(fresh,ty)]
    inferred={k:t for k,t in m.scope.bind if not t}
    requirement=partial.previous.conjunction(cond) if cond else "true"
    proof=call if with_call else ""
    assertion="let "+label+" = ("+m.scope.goal+");\nassert("+label+");"
    if inferred:
        quant=j.sr.Quant(inferred,requirement,m.scope.goal,())
        proof=j.sr.introduced(quant,proof+"\n"+assertion)
    else:
        proof="if "+requirement+" {\n"+proof+"\n"+assertion+"\n}"
    params=j.p.arg(target.node,"parameters")
    name=j.p.arg(target.node,"name")
    post=next(n for n in j.p.rep.walk(target.node) if n.type=="ensures_clause")
    body=j.p.arg(target.node,"body")
    inner=params.text[1:-1].rstrip()
    args=(", ".join(k+": "+t for k,t in types)).encode()
    extended=b"("+inner+(b", " if inner and not inner.endswith(b",") else b" ")+args+b")"
    # Keep the calling signature for every other function in the scratch file.
    # The companion inherits the target generics, preconditions and impl context.
    header=(raw[target.node.start_byte:name.start_byte]+helper_name.encode()+raw[name.end_byte:params.start_byte]+
            extended+raw[params.end_byte:post.start_byte]+b"ensures true,\n"+raw[post.end_byte:body.start_byte])
    scratch=(raw[:post.start_byte]+b"ensures true,\n"+raw[post.end_byte:body.start_byte]+b"{}\n"+
             header+b"{\n"+proof.encode()+b"\n}"+raw[body.end_byte:])
    return scratch.decode(),label


def question(target,m):
    needs,_=m.contract()
    scope={**target.params,**dict(m.scope.bind)}
    givens=[*m.scope.guards,*(j.fs.text(n) for n in j.clauses(target,"requires"))]
    required=partial.previous.syntax.words(" ".join(needs))
    ranked=sorted(enumerate(givens),key=lambda x:(-len(required & partial.previous.syntax.words(x[1])),x[0]))
    lines=["Find a witness for HOLE. Return a JSON array of at most three Verus expressions.",
           "Type "+m.decl.params[m.hole], "Locals "+", ".join(k+": "+v for k,v in scope.items()),
           *("Must hold: "+v for v in needs)]
    for _,g in ranked[:4]:
        if sum(map(len,lines))+len(g)<2400:
            lines.append("Given "+g)
    return "\n".join(lines)


def expressions(text,prompt):
    try:
        xs=json.loads(re.sub(r"^~~~(?:json)?\s*|\s*~~~$","",text.strip().replace(chr(96)*3,"~~~"),flags=re.I))
    except ValueError:
        return []
    if not isinstance(xs,list):
        return []
    result=[]
    allowed=partial.previous.syntax.words(prompt) | {"as","nat","int","true","false"}
    for v in xs[:3]:
        if not isinstance(v,str) or len(v.encode())>4096 or ";" in v or partial.previous.syntax.TRUST.search(v):
            continue
        root=partial.syntax.parse_formula(v)
        if root is None:
            continue
        nodes=list(j.p.rep.walk(root))
        binders=set()
        for n in nodes:
            if n.type=="closure_parameters":
                binders.update(j.sr.parameters(n))
        if len(nodes)>250 or partial.previous.syntax.words(v)-allowed-binders:
            continue
        if any(n.type in {"macro_invocation","assignment_expression","unsafe_block","return_expression",
                          "function_item","proof_block","assert_expression","attribute_item"} for n in nodes):
            continue
        result.append(v)
    return list(dict.fromkeys(result))
