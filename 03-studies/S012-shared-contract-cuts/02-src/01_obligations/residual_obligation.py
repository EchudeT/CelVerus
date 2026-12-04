"""Project the remaining verifier obligation at a checked candidate's call site."""
import re

import path_induction as syntax
from loop_call_preconditions import call_parts, substitute


def compact(value):
    return " ".join(value.split())


def spelling(value):
    return re.sub(r"\s+", "", value).rstrip(",;")


def focus(diagnostic):
    """Prefer a failing premise to a downstream postcondition on the same candidate."""
    for kind, label in (("precondition not satisfied", "failed precondition"),
                        ("assertion failed", "assertion failed"),
                        ("postcondition not satisfied", "failed this postcondition")):
        for line in diagnostic.splitlines():
            if kind in line:
                parts = line.split(" | ")
                formula = next((p[len(label)+1:].strip() for p in parts if p.startswith(label+":")), "")
                site = next((p[6:] for p in parts if p.startswith("here: ")), "")
                if formula or site:
                    return kind, formula or site, site
                # The native adapter supplies rustc's multiline rendered diagnostic.
                block = diagnostic.partition(line)[2].split("\nerror:")[0]
                marked = [s.split("|",1)[1].strip() for s in block.splitlines()
                          if re.match(r"\s*\d+\s*\|",s)]
                if marked:
                    return kind, " ".join(marked[:3]), ""
    return None


def statements(body):
    raw = ("verus! { proof fn candidate() {\n"+body+"\n} }").encode()
    return [n for n in syntax.rep.walk(syntax.rep.syntax().parse(raw).root_node)
            if n.type=="call_expression"]


def relations(node):
    """Read binary predicate applications together with their enclosing expression."""
    for call in syntax.rep.walk(node):
        if call.type != "call_expression":
            continue
        name, args = call_parts(call)
        if len(args)!=2:
            continue
        left,right = args
        # A method receiver is a child of its function expression.
        if not (node.start_byte <= left.start_byte < left.end_byte <= right.start_byte):
            continue
        text = node.text
        a,b = left.start_byte-node.start_byte,left.end_byte-node.start_byte
        c,d = right.start_byte-node.start_byte,right.end_byte-node.start_byte
        shape = spelling((text[:a]+b"$L"+text[b:c]+b"$R"+text[d:]).decode())
        yield name,shape,syntax.txt(left),syntax.txt(right),a,b


def composition(catalog, relation):
    """Find a repository contract with the inference rule R(x,y), R(y,z) => R(x,z)."""
    for decl in catalog.decls:
        if decl.mode!="proof":
            continue
        posts = syntax.clause(decl.node,"ensures")
        if not any(relation.encode() in q.text for q in posts):
            continue
        premises = {(s,spelling(l),spelling(r)) for q in syntax.clause(decl.node,"requires")
                    for n,s,l,r,_,_ in relations(q) if n==relation}
        for q in posts:
            for name,shape,x,z,_,_ in relations(q):
                if name==relation and any(s==shape and l==spelling(x) and (s,m,spelling(z)) in premises
                                          and m not in (l,spelling(z)) for s,l,m in premises):
                    return decl
    return None


def project(task, body, diagnostics):
    fault = focus(diagnostics)
    if not fault:
        return None
    kind, goal, site = fault
    catalog = task.view.cat
    initial = {spelling(syntax.txt(n)) for n in statements(task.initial)}
    calls = statements(body)
    calls.sort(key=lambda n:(bool(site and spelling(syntax.txt(n)) in spelling(site)),
                             spelling(syntax.txt(n)) not in initial,n.start_byte),reverse=True)
    context = []
    mode = "verifier span"
    for call in calls:
        name,actuals = call_parts(call)
        choices = [d for d in catalog.byname.get(name,()) if len(d.params)==len(actuals)
                   and d.mode in ("proof","exec") and d is not task.decl]
        if len(choices)!=1:
            continue
        decl = choices[0]
        env = {p:syntax.txt(v) for p,v in zip(decl.params,actuals) if p!=syntax.txt(v)}
        for role in (("requires",) if kind.startswith("precondition") else ("ensures",)):
            for q in syntax.clause(decl.node,role):
                if role=="requires" and spelling(syntax.txt(q))!=spelling(goal):
                    continue
                try:
                    formula = substitute(q,env) if env else compact(syntax.txt(q))
                except ValueError:
                    continue
                context.append(f"At {compact(syntax.txt(call))}: {role} {formula}")
                if role=="requires":
                    goal,mode = formula,"instantiated premise"
                    break
                # Project a compositional subgoal only when the shared starting
                # expression and enclosing context agree and a composition rule exists.
                if kind!="postcondition not satisfied":
                    continue
                for n,shape,left,right,_,_ in relations(q):
                    for end in syntax.clause(task.decl.node,"ensures"):
                        for m,other,l,r,a,b in relations(end):
                            if env or (n,shape,spelling(left))!=(m,other,spelling(l)) or spelling(r)==spelling(right):
                                continue
                            law = composition(catalog,n)
                            if law:
                                goal = compact((end.text[:a]+right.encode()+end.text[b:]).decode())
                                context.append("Composition contract: "+law.name)
                                mode="relation composition"
                                break
                        if mode=="relation composition":
                            break
                    if mode=="relation composition":
                        break
                if mode=="relation composition" or len(context)>=3:
                    break
        if context:
            break
    return dict(kind=kind,goal=goal[:1600],mode=mode,site=site[:600],context=context[:3])


def insert_step(body, fragment, site, *, scoped=False):
    """Insert a model's proof statements at matching statements or before the result expression."""
    prefix = b"verus! { proof fn candidate() {\n"
    raw = body.encode()
    root = syntax.rep.syntax().parse(prefix+raw+b"\n} }").root_node
    fn = next((n for n in syntax.rep.walk(root) if n.type=="function_item"),None)
    block = syntax.arg(fn,"body") if fn else None
    if block is None:
        return
    positions = []
    if site:
        for n in syntax.rep.walk(block):
            if n.parent and n.parent.type=="block" and spelling(site) in spelling(syntax.txt(n)):
                positions.append((len(n.text),n.start_byte-len(prefix)))
    points = [p for _,p in sorted(positions)[:3]]
    if scoped:
        names = set(re.findall(r"\b[A-Za-z_]\w*\b",fragment))
        bindings = []
        for inner in syntax.rep.walk(block):
            if inner.type != "block" or inner == block:
                continue
            bound = set()
            for stmt in inner.named_children:
                if stmt.type == "let_declaration":
                    pat = syntax.arg(stmt,"pattern")
                    if pat:
                        bound.update(re.findall(r"\b[A-Za-z_]\w*\b",syntax.txt(pat)))
            if names & bound:
                last = inner.named_children[-1]
                end = inner.end_byte-1 if last.type in ("expression_statement","let_declaration") else last.start_byte
                bindings.append((-len(names & bound),end-len(prefix)))
        points = [pos for _,pos in sorted(bindings)[:3]] + points
    tail = next((n for n in reversed(block.named_children) if n.type not in ("line_comment","block_comment")),None)
    points.append(tail.start_byte-len(prefix) if tail and tail.type not in ("expression_statement","let_declaration") else len(raw))
    for pos in dict.fromkeys(points):
        yield (raw[:pos]+b"\n"+fragment.encode()+b"\n"+raw[pos:]).decode()
