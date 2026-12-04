"""Instantiate repository call preconditions and pull them back to a loop header."""
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
import re

import binding_closure
import loop_obligations as loops

a = loops.syntax
arg, txt = a.arg, a.txt
IDENT = re.compile(r"[A-Za-z_]\w*")


def substitute(node, env):
    """Simultaneous, capture-avoiding substitution of expression leaves."""
    if isinstance(node, str):
        node = a.logic.fs.node(node)
    if node is None:
        raise ValueError("unparsed formula")
    patches = []
    def visit(n, local):
        if n.type in {"line_comment","block_comment"}:
            patches.append((n.start_byte-node.start_byte,n.end_byte-node.start_byte,b" "))
            return
        if n.type in {"closure_expression","choose_expression","quantifier_expression"}:
            params = next((c for c in n.named_children if c.type=="closure_parameters"),None)
            if params is None:
                raise ValueError("unknown binder")
            bound = set(a.j.sr.parameters(params))
            remaining = {k:v for k,v in local.items() if k not in bound}
            if any(bound & a.logic.words(v) for v in remaining.values()):
                raise ValueError("capture")
            for c in n.named_children:
                if c != params:
                    visit(c,remaining)
            return
        if n.type in {"block","let_declaration","closure_parameters"} and local.keys() & a.logic.words(txt(n)):
            raise ValueError("nested lexical binding")
        if n.type in {"identifier","self"} and txt(n) in local:
            if n.parent and (arg(n.parent,"name")==n or arg(n.parent,"function")==n):
                return
            v=local[txt(n)]
            text=v if IDENT.fullmatch(v) else "("+v+")"
            patches.append((n.start_byte-node.start_byte,n.end_byte-node.start_byte,text.encode()))
            return
        for c in n.named_children:
            visit(c,local)
    visit(node,env)
    raw=node.text
    for lo,hi,value in reversed(patches):
        raw=raw[:lo]+value+raw[hi:]
    return " ".join(raw.decode().split())


def call_parts(call):
    fn,args=arg(call,"function"),arg(call,"arguments")
    if fn is None or args is None:
        return "",[]
    if fn.type=="generic_function":
        fn=arg(fn,"function") or fn.named_children[0]
    values=[n for n in args.named_children if n.type not in a.SKIP]
    if fn.type=="field_expression":
        return txt(arg(fn,"field")),[arg(fn,"value"),*values]
    return txt(arg(fn,"name") or fn).split("::")[-1],values


@lru_cache(maxsize=32)
def library_tree(path):
    return a.p.rep.syntax().parse(Path(path).read_bytes()).root_node


def declared_clause(search, location, *, root=None):
    path=location["file_name"]
    if root is None and Path(path).name=="candidate.rs":
        root=search.target.node
        while root.parent:
            root=root.parent
    elif root is None:
        path=Path(path).resolve()
        if not path.is_relative_to(search.cat.vstd.resolve()) or not path.is_file():
            return None
        root=library_tree(str(path))
    line=location["line_start"]-1
    col=location["column_start"]-1
    def descend(n):
        if n.type=="requires_clause":
            for q in n.named_children:
                if q.type not in a.SKIP and q.start_point <= (line,col) < q.end_point:
                    return q
        for c in n.named_children:
            if c.start_point[0]<=line<=c.end_point[0]:
                if (q:=descend(c)) is not None:
                    return q
        return None
    clause=descend(root)
    if clause is None:
        return None
    decl=clause.parent
    while decl and decl.type not in ("function_item","function_signature_item","assume_specification_item"):
        decl=decl.parent
    if decl is None:
        return None
    formal=[]
    for n in arg(decl,"parameters").named_children:
        if n.type=="self_parameter":
            formal.append("self")
        elif n.type=="parameter":
            formal.append(txt(arg(n,"pattern")))
        elif n.type not in a.SKIP:
            return None
    name=txt(arg(decl,"name") or arg(decl,"target")).split("::")[-1]
    return name,formal,clause,decl


def scope_at(search, site):
    scope=a.lexical_env(site,site.start_byte,a.bound_params(search.target.params))
    types=binding_closure.TermTypes(search.cat,search.target)
    ancestors=[]
    n=site
    while n and n!=search.target.node:
        if n.type=="block":
            ancestors.append(n)
        n=n.parent
    for block in reversed(ancestors):
        for child in block.named_children:
            if child.end_byte>site.start_byte:
                break
            let=unwrap_stmt(child)
            if let.type=="let_declaration" and (v:=arg(let,"value")) is not None:
                k=txt(arg(let,"pattern"))
                if IDENT.fullmatch(k):
                    scope[k]=txt(arg(let,"type")) or types.infer(txt(v),scope) or ""
    return scope


def unwrap_stmt(n):
    while n.type in {"declaration_with_attrs","expression_statement"} and n.named_children:
        n=n.named_children[-1] if n.type=="declaration_with_attrs" else n.named_children[0]
    return n


def spec_value(node, search, scope, resolved):
    """Use Verus views and declared result equalities for executable projections."""
    patches=[]
    def visit(n):
        if n.type in ("block","assignment_expression","macro_invocation","await_expression"):
            raise ValueError("opaque executable expression")
        if n.type=="call_expression":
            name,vs=call_parts(n)
            if name=="borrow" and len(vs)==1 and re.search(r"\b(?:Ghost|Tracked)\s*<",scope.get(txt(vs[0]),"")):
                return "(" + txt(vs[0]) + "@)"
            decls=[d for d in search.cat.byname.get(name,()) if len(d.params)==len(vs)]
            if n.start_byte in resolved:
                decls=[d for d in decls if (d.file,d.line)==resolved[n.start_byte]]
            if len(decls)==1:
                d=decls[0]
                ret=arg(d.node,"return_type")
                ret_name=next((txt(c) for c in ret.named_children if c.type=="identifier"),"") if ret and ret.type=="named_return_type" else ""
                for post in a.j.clauses(d,"ensures"):
                    left,right=arg(post,"left"),arg(post,"right")
                    if left and right and ret_name and txt(arg(post,"operator")) in ("==","==="):
                        for side,value in ((left,right),(right,left)):
                            if txt(side) in (ret_name,"*"+ret_name) and ret_name not in a.logic.words(txt(value)):
                                projected=instantiate(search,n,d.params,value,scope,resolved)
                                return projected if txt(side)==ret_name else "(&("+projected+"))"
            # Verus resolves when_used_as_spec at type checking; opaque exec-only
            # calls can therefore be rejected as candidates, never used as axioms.
        return None
    def walk(n):
        replacement=visit(n)
        if replacement is not None:
            patches.append((n.start_byte-node.start_byte,n.end_byte-node.start_byte,replacement.encode()))
        else:
            for c in n.named_children:
                walk(c)
    walk(node)
    raw=node.text
    for lo,hi,v in reversed(patches):
        raw=raw[:lo]+v+raw[hi:]
    return raw.decode()


def instantiate(search, call, params, clause, scope, resolved):
    _,values=call_parts(call)
    if len(params)!=len(values) or re.search(r"\bold\s*\(",txt(clause)):
        raise ValueError("pre-state or arity")
    env={}
    for name,value in zip(params,values):
        wrapper=re.fullmatch(r"(Ghost|Tracked)\((\w+)\)",name)
        if wrapper:
            actual,term=call_parts(value) if value.type=="call_expression" else ("",[])
            name=wrapper[2]
            v=spec_value(term[0],search,scope,resolved) if actual==wrapper[1] and len(term)==1 else "("+spec_value(value,search,scope,resolved)+"@)"
        elif IDENT.fullmatch(name):
            v=spec_value(value,search,scope,resolved)
        else:
            raise ValueError("unsupported parameter pattern")
        env[name]=v
    return substitute(clause,env)


def prefix(loop, call):
    # Record the original evaluation order. Guards are substituted together with
    # the goal when crossing an earlier assignment during the reverse pass.
    body=arg(loop,"body")
    n=call
    chunks=[]
    while n!=body:
        parent=n.parent
        if parent is None:
            raise ValueError("outside loop")
        if parent.type=="block":
            chunks.append([("statement",s) for s in parent.named_children if s.end_byte<=n.start_byte and s.type not in a.SKIP])
        elif parent.type=="if_expression":
            condition=arg(parent,"condition")
            if n==arg(parent,"consequence") or n==arg(parent,"alternative"):
                chunks.append([("guard" if n==arg(parent,"consequence") else "else",condition)])
        elif parent.type in loops.LOOPS | {"match_arm","closure_expression"}:
            raise ValueError("unsupported path")
        n=parent
    return [x for chunk in reversed(chunks) for x in chunk]


def rewind(search, operations, formula, scope, resolved, value_only=False):
    substitutions=[]
    for kind,n in reversed(operations):
        if kind in ("guard","else"):
            guard=spec_value(n,search,scope,resolved)
            if kind=="else":
                guard="!("+guard+")"
            formula="("+guard+") ==> ("+formula+")"
            continue
        stmt=unwrap_stmt(n)
        relevant=a.logic.words(formula)
        op=None
        if stmt.type=="let_declaration":
            name,v=txt(arg(stmt,"pattern")),arg(stmt,"value")
            if not IDENT.fullmatch(name) and a.logic.words(name)&relevant:
                raise ValueError("destructured binding")
        elif stmt.type in ("assignment_expression","compound_assignment_expr"):
            v=arg(stmt,"right")
            name=txt(arg(stmt,"left"))
            if not IDENT.fullmatch(name) and relevant & a.logic.words(name):
                raise ValueError("heap assignment")
            if (symbol:=txt(stmt)[len(name):].lstrip()).startswith(("+=","-=","*=")):
                op=symbol[0]
            elif stmt.type=="compound_assignment_expr":
                raise ValueError("compound assignment")
        else:
            if stmt.type=="if_expression" and not arg(stmt,"alternative"):
                then=arg(stmt,"consequence")
                direct=[unwrap_stmt(x) for x in then.named_children if x.type not in a.SKIP] if then else []
                if direct and direct[-1].type in ("return_expression","break_expression"):
                    guard=spec_value(arg(stmt,"condition"),search,scope,resolved)
                    if not value_only:
                        formula="!("+guard+") ==> ("+formula+")"
                    continue
            # A prior conditional update of a live variable needs a join; keep
            # this projection within straight-line, guarded paths.
            for x in loops.own_nodes(stmt):
                if x.type in ("assignment_expression","compound_assignment_expr") and relevant & a.logic.words(txt(arg(x,"left"))):
                    raise ValueError("intervening conditional write")
            continue
        if name not in relevant:
            continue
        if v is None:
            raise ValueError("uninitialized binding")
        value=spec_value(v,search,scope,resolved)
        if op:
            value=f"{name} {op} ({value})"
        formula=substitute(formula,{name:value})
        substitutions.append((name,value))
        if len(formula)>680:
            raise ValueError("formula budget")
    return formula,substitutions


@dataclass
class Need:
    call: str
    declaration: str
    formal: str
    actual: str
    header: str
    substitutions: list
    source: str
    next_requirement: str
    successors: dict


def pull(search, header, diagnostics):
    calls=[n for n in loops.own_nodes(arg(header.loop,"body")) if n.type=="call_expression"]
    work=[]
    resolved={}
    for msg in diagnostics:
        if msg.get("message")!="precondition not satisfied":
            continue
        primary=next((z for z in msg["spans"] if z["is_primary"] and Path(z["file_name"]).name=="candidate.rs"),None)
        if not primary:
            continue
        # rustc reports offsets in normalized LF bytes, matching the masked catalog.
        call=next((c for c in calls if (c.start_byte,c.end_byte)==(primary["byte_start"],primary["byte_end"])),None)
        if call is not None:
            for z in msg["spans"]:
                if z.get("label")=="failed precondition" and (d:=declared_clause(search,z)):
                    if call_parts(call)[0]==d[0]:
                        path=Path(z["file_name"])
                        file=path.relative_to(search.cat.vstd).as_posix() if path.is_relative_to(search.cat.vstd) else "src/lib.rs"
                        resolved[call.start_byte]=(file,d[3].start_point[0]+1)
                        work.append((call,*d[:3],"verifier"))
    for call in calls:
        name,values=call_parts(call)
        ds=[d for d in search.cat.byname.get(name,()) if len(d.params)==len(values) and d is not search.target]
        if len(ds)==1:
            work.extend((call,name,list(ds[0].params),q,"catalog") for q in a.j.clauses(ds[0],"requires"))
    scope=scope_at(search,header.loop)
    inside={txt(arg(n,"pattern")) for n in loops.own_nodes(arg(header.loop,"body")) if n.type=="let_declaration"}
    result={}
    for call,name,params,clause,origin in work:
        try:
            actual=instantiate(search,call,params,clause,scope,resolved)
            formula,steps=rewind(search,prefix(header.loop,call),actual,scope,resolved)
        except ValueError:
            continue
        if (a.logic.words(formula) & (inside-scope.keys())) or len(formula)>680:
            continue
        end=[("statement",c) for c in arg(header.loop,"body").named_children if c.type not in a.SKIP]
        try:
            next_req,_=rewind(search,end,formula,scope,resolved)
            if any(n.type=="continue_expression" for n in loops.own_nodes(arg(header.loop,"body"))):
                next_req=""
        except ValueError:
            next_req=""
        successors={}
        if next_req:
            for k in scope:
                if k not in a.logic.words(formula) or not scope[k]:
                    continue
                try:
                    value,_=rewind(search,end,k,scope,resolved,value_only=True)
                except ValueError:
                    continue
                if k!=value and len(value)<=360 and value in next_req:
                    successors[k]=value
        result.setdefault(formula,Need(txt(call),name,txt(clause),actual,formula,steps,origin,next_req,successors))
    return sorted(result.values(),key=lambda x:(x.source!="verifier",len(x.header))),scope
