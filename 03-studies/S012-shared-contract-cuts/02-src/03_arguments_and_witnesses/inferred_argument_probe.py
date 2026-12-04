"""Let Verus infer the arbitrary witness type from its use in the original caller."""
import sufficient_argument as previous


def probe(raw, target, m, with_call):
    j=previous.j
    fresh="contract_witness"
    while fresh.encode() in raw:
        fresh+="_"
    tag,label=fresh+"_tag",fresh+"_goal"
    env={**m.bound,m.hole:fresh}
    needs=[*m.scope.guards,*(j.fs.replace(n,env) for n in j.clauses(m.decl,"requires"))]
    bindings={**dict(m.scope.bind),fresh:""}
    arguments=", ".join(bindings) if len(bindings)>1 else fresh
    trigger="#[trigger] "+tag+"(("+arguments+"))"
    condition="("+trigger+") && ("+previous.partial.previous.conjunction(needs)+")"
    call=j.ct.induction.branch.call_text(m.decl.name if "self" in m.decl.params else m.path,m.decl.params,env)
    # The dead occurrence supplies precisely the same Rust type constraints to the control.
    step=call if with_call else "if false { "+call+" }"
    inner=step+"\nlet "+label+" = ("+m.scope.goal+");\nassert("+label+");"
    quant=j.sr.Quant(bindings,condition,m.scope.goal,())
    body="spec fn "+tag+"<U>(v: U) -> bool { true }\n"+j.sr.introduced(quant,inner)
    node=next(n for n in j.p.rep.walk(target.node) if n.type=="ensures_clause")
    patched=previous.partial.previous.syntax.patch(raw,target,body,"").encode()
    return (patched[:node.start_byte]+b"ensures true,\n"+patched[node.end_byte:]).decode(),label
