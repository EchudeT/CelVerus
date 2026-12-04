"""Enumerate proof operations supported by a local sequent's AST and visible definitions."""
from collections import deque

import call_premises as cp
import guarded_induction as definitions
import observation_inference as obs
import spec_projection

a, pre, arg, txt = cp.a, cp.pre, cp.arg, cp.txt


def reachable(search, roots):
    queue=deque((root,search.target,0) for root in roots)
    names=[]
    used=set()
    while queue and len(names)<8:
        root,owner,depth=queue.popleft()
        for n in a.walk(root):
            app=definitions.spec_application(n) if n.type=="call_expression" else None
            if not app:
                continue
            path,args,method=app
            item=spec_projection.instance(search,owner,n) if method else None
            decl=item[0] if item else definitions.resolve(search.cat,owner,path,len(args),method)
            if decl is None or decl in used:
                continue
            used.add(decl)
            path=search.cat.call_owner(decl,search.target)
            body=arg(decl.node,"body")
            if not path or body is None:
                continue
            names.append(path)
            if len(names)==8:
                break
            if depth<2 and len(body.text)<1600:
                queue.append((body,decl,depth+1))
    return names


def tasks(search,verdict):
    facts=[obs.compact(q) for q in a.j.clauses(search.target,"requires")]
    for need in cp.resolve(search,verdict)[:1]:
        yield need.statement.start_byte,need.actual,[*cp.control_facts(need.call),*facts],"call"
    _,failed=obs.output_goals(search,verdict)
    body=arg(search.target.node,"body")
    if body is None or not failed:
        return
    children=[n for n in body.named_children if n.type not in a.SKIP]
    point=body.end_byte-1
    env={}
    name=obs.origins.result_name(search.target)
    if children and not children[-1].text.rstrip().endswith(b";"):
        tail=pre.unwrap_stmt(children[-1])
        if tail.type not in ("identifier","self","field_expression","integer_literal","boolean_literal"):
            return
        point=children[-1].start_byte
        if name:
            env[name]=txt(tail)
    try:
        goal=pre.substitute(failed[0],env)
    except ValueError:
        return
    yield point,goal,facts,"return"


def steps(search, goal, facts):
    if not obs.usable(goal):
        return
    facts=sorted(obs.distinct(v for v in facts if obs.usable(v) and obs.overlaps(v,goal)),
                 key=lambda v:-obs.overlaps(v,goal))[:5]
    roots=[n for v in [goal,*facts] if (n:=a.logic.fs.node(v)) is not None]
    names=reachable(search,roots)
    if names:
        yield "unfold", "\n".join("reveal("+name+");" for name in names)+"\nassert("+goal+");"
    ops={txt(arg(n,"operator")) for root in roots for n in a.walk(root) if n.type=="binary_expression"}
    solver="bit_vector" if ops & {"^","<<",">>","&","|"} else "nonlinear_arith" if ops & {"*","%","/"} else ""
    if solver:
        premise=" requires "+", ".join("("+v+")" for v in facts) if facts else ""
        yield solver, "assert("+goal+") by ("+solver+")"+premise+";"


def run(search,verdict,check,rec):
    attempts=0
    for point,goal,facts,site in tasks(search,verdict):
        for kind,proof in steps(search,goal,facts):
            if attempts==2:
                return False
            attempts+=1
            if search.target.mode=="exec":
                proof="proof {\n"+proof+"\n}"
            source=(search.raw[:point]+("\n"+proof+"\n").encode()+search.raw[point:]).decode()
            rec.setdefault("local_actions",[]).append([site,kind])
            if check(source,["program","local_action",kind]):
                rec["stage"]="program"
                return True
    return False
