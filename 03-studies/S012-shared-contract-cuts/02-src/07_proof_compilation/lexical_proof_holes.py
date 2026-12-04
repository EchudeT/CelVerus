"""Lower model sketches at their actual lexical scopes in the unmodified caller contract."""
from dataclasses import dataclass
from itertools import product

import proof_sketch_join as join

e,p=join.proof,join.j.p
HOLE=join.HOLE


def tree(raw):
    return p.rep.syntax().parse(raw).root_node


def edits(text, target):
    parts=e.local.sections(text)
    normalized=join.decode(text)
    for kind in ("plan","step","rust","verus"):
        if kind not in parts:
            continue
        field="rust" if kind=="verus" else kind
        value=parts[kind]
        # Always take the caller's signature from the masked input; use only a body and its metric.
        if value.lstrip().startswith("decreases "):
            value="proof fn "+target.name+"() "+value
        raw=("verus! {\n"+value+"\n}").encode()
        node=next((n for n in p.rep.walk(tree(raw)) if n.type=="function_item" and
                   p.arg(n,"name") is not None and p.arg(n,"name").text.decode()==target.name),None)
        if node is None or (body:=p.arg(node,"body")) is None:
            continue
        clean=e.local.clean_stmts(body.text[1:-1].decode())
        if clean is not None:
            normalized[field]=clean
            measure=", ".join(n.text.decode() for n in p.clause(node,"decreases"))
            if measure and e.boolean(measure):
                normalized["measure"]=measure
    return normalized


def contains(node,position):
    return node is not None and node.start_byte<=position<node.end_byte


@dataclass(frozen=True)
class Site:
    state: object
    goal_known: bool


def locations(body,root):
    raw=("verus! { proof fn sketch() {\n"+body+"\n} }").encode()
    holes=[]
    for leaf in p.rep.walk(tree(raw)):
        if leaf.type!="block_comment" or leaf.text!=HOLE.encode():
            continue
        binding=dict(root.bind)
        guards=list(root.guards)
        goal=root.goal
        inner=False
        line=[]
        node=leaf.parent
        while node is not None:
            line.append(node)
            node=node.parent
        for node in reversed(line):
            if node.type=="if_expression":
                cond=p.arg(node,"condition")
                if cond is not None:
                    test=cond.text.decode()
                    guards.append(test if contains(p.arg(node,"consequence"),leaf.start_byte) else "!("+test+")")
            elif node.type=="assert_by_block_expression" and node.named_children:
                goal=node.named_children[0].text.decode()
                inner=True
            elif node.type=="assert_forall_expression":
                items=node.named_children
                closure=items[0]
                params=p.arg(closure,"parameters")
                prop=p.arg(closure,"body")
                if params is not None:
                    binding.update(join.j.sr.parameters(params))
                if prop is not None:
                    goal=prop.text.decode()
                    if len(items)>=3:
                        guards.append(goal)
                        goal=items[-2].text.decode()
                    inner=True
            elif node.type=="block":
                for stmt in node.named_children:
                    if stmt.end_byte>leaf.start_byte:
                        break
                    expr=stmt.named_children[0] if stmt.type=="expression_statement" and stmt.named_children else stmt
                    if expr.type in ("assert_expression","assert_by_block_expression") and expr.named_children:
                        guards.append(expr.named_children[0].text.decode())
        holes.append(Site(e.State(goal,tuple(join.unique(guards)),tuple(binding.items())),inner))
    return holes


def obligations(body):
    """Place an implicit hole at single mathematical assertions already chosen by the model."""
    prefix=b"verus! { proof fn sketch() {\n"
    raw=prefix+body.encode()+b"\n} }"
    edits=[]
    for n in p.rep.walk(tree(raw)):
        if n.type!="assert_expression" or not n.named_children:
            continue
        end=n.end_byte
        edit=(raw[len(prefix):end]+(" by { "+HOLE+" }").encode()+raw[end:-4]).decode()
        edits.append(edit)
    return edits[:6]


def fills(ev,site,names):
    state=site.state
    named=list(join.named_calls(ev,state,names))
    tactics=list(ev.tactics(state))
    selected=named+[b for k,b in tactics if b and k not in ("nonlinear_arith","bit_vector")]
    goal=state.goal
    for n in e.local.words(goal):
        for decl in ev.cat.byname.get(n,()):
            if decl.mode!="spec" or decl.library:
                continue
            path=ev.cat.call_owner(decl,ev.target)
            block=p.arg(decl.node,"body")
            if path and block is not None and n in e.local.words(block.text.decode()):
                selected.append("reveal_with_fuel("+path+", 2);")
    if site.goal_known:
        selected.extend(b for k,b in tactics if b and k in ("nonlinear_arith","bit_vector"))
    return join.unique(selected)[:8]


def emit(book,ev,root):
    plans=book.plans[:12]
    metrics=join.unique(book.measures)[:4]+[("","")]
    for plan in plans:
        for m,src in metrics:
            erased=plan.body.replace(HOLE,"")
            yield join.Candidate(erased,erased,m,join.combine(plan.sources,(src,) if src else ()),())
    names=" ".join(v for v,_ in book.names[-3:])
    for implicit in (False,True):
        for plan in plans:
            bodies=obligations(plan.body) if implicit else [plan.body]
            for body in bodies:
                sites=locations(body,root)
                if not 1<=len(sites)<=2:
                    continue
                options=[["",*fills(ev,site,names)] for site in sites]
                sources=[{stmt:k for name,k in book.names[-3:] for stmt in join.named_calls(ev,site.state,name)}
                         for site in sites]
                combos=sorted(product(*options),key=lambda seq:(sum(bool(x) for x in seq),sum(map(len,seq))))
                for combo in combos:
                    if not any(combo):
                        continue
                    code=body
                    for v in combo:
                        code=code.replace(HOLE,v,1)
                    ids=tuple(mapping[v] for v,mapping in zip(combo,sources) if v in mapping)
                    for m,src in metrics:
                        yield join.Candidate(code,plan.body.replace(HOLE,""),m,
                                             join.combine(plan.sources,(*ids,*((src,) if src else ()))),
                                             tuple(s for s in combo if s))
