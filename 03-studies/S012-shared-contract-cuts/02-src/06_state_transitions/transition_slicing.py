"""Isolate open arms of a match-defined relation and slice visible definitions by state fields."""
from collections import deque
from dataclasses import dataclass
import re

import spec_projection as project

p, fs = project.p, project.fs


@dataclass
class Arm:
    pattern: str
    expr: object
    env: dict
    owner: object


@dataclass
class Transition:
    selector: str
    arms: list
    def assemble(self,steps,active=None):
        branches=[]
        for i,arm in enumerate(self.arms):
            # In a probe the verifier checks just the active arms; delivery always passes active=None.
            body=steps.get(i,"") if active is None or i in active else "assume(false);"
            branches.append(arm.pattern+" => {\n"+body+"\n},")
        return "match "+self.selector+" {\n"+"\n".join(branches)+"\n}"


def decl_for(cat,caller,node):
    app=project.guard.spec_application(node)
    if not app:
        return None
    path,args,is_method=app
    name=path.split("::")[-1]
    ds=[d for d in cat.byname.get(name,()) if not d.library and d.mode=="spec" and
        len(d.params)==len(args) and ("self" in d.params)==is_method and p.arg(d.node,"body") is not None]
    if is_method and args:
        receiver=fs.text(args[0])
        ty=caller.owner if receiver=="self" else caller.params.get(receiver,"")
        if ty:
            owner=ty.split("<")[0].split("::")[-1].strip("& ")
            ds=[d for d in ds if d.owner.split("<")[0].split("::")[-1]==owner]
    elif "::" in path:
        ds=[d for d in ds if d.key==path.removeprefix("crate::") or d.key.endswith("::"+path)]
    if len(ds)!=1:
        return None
    d=ds[0]
    if d.module!=caller.module:
        body=p.arg(d.node,"body")
        if not(d.public and re.search(rb"\bopen\b",d.node.text[:body.start_byte-d.node.start_byte])
               and cat.call_owner(d,caller)):
            return None
    return d,args


def transition(search):
    for pre in p.clause(search.target.node,"requires"):
        for call in p.rep.walk(pre):
            resolved=decl_for(search.cat,search.target,call)
            if not resolved:
                continue
            decl,args=resolved
            root=project.spec.simple(decl)
            if root is None or root.type!="match_expression":
                continue
            env=dict(zip(decl.params,map(fs.text,args)))
            selector=env.get(fs.text(p.arg(root,"value")),"")
            branches=[a for a in p.arg(root,"body").named_children if a.type=="match_arm"]
            if not selector or not 2<=len(branches)<=32:
                continue
            arms=[]
            for a in branches:
                pat=p.arg(a,"pattern")
                head=fs.text(pat)
                if " if " in head or len(head)>200:
                    break
                # Pattern bindings shadow formals throughout this arm.
                names=set(re.findall(r"\b[a-z_]\w*\b",head))
                arms.append(Arm(head,p.arg(a,"value"),{k:v for k,v in env.items() if k not in names},decl))
            if len(arms)==len(branches):
                return Transition(selector,arms)


def field_reads(node):
    fields=set()
    for n in p.rep.walk(node):
        if n.type=="field_expression" and (not n.parent or n.parent.type!="call_expression" or
                                           p.arg(n.parent,"function")!=n):
            fields.add(fs.text(p.arg(n,"field")))
    return fields


def goal_fields(search):
    fields=set()
    queue=deque((search.target,n,0) for n in p.clause(search.target.node,"ensures"))
    visited=set()
    while queue and len(visited)<20:
        caller,expr,depth=queue.popleft()
        fields.update(field_reads(expr))
        if depth>=3:
            continue
        for n in p.rep.walk(expr):
            hit=decl_for(search.cat,caller,n)
            if hit and hit[0].key not in visited:
                d=hit[0]
                visited.add(d.key)
                queue.append((d,p.arg(d.node,"body"),depth+1))
    return fields


def local_card(search,arm,fields):
    """Rank instantiated equations and guards reachable from this branch, without reading proof bodies."""
    queue=deque([(arm.owner,arm.expr,arm.env,0)])
    seen=set()
    lines={}
    while queue and len(seen)<25:
        caller,expr,env,depth=queue.popleft()
        try:
            for clause in project.guard.conjuncts(expr):
                txt=fs.replace(clause,env)
                hits=fields & field_reads(clause)
                if 0<len(txt)<=430:
                    eq=p.binary(clause,"==") or p.binary(clause,"===")
                    lhs=field_reads(eq[0]) if eq else set()
                    priority=(bool(fields&lhs),len(hits),bool(eq),-depth,-len(txt))
                    lines[txt]=max(priority,lines.get(txt,priority))
            if depth>=3:
                continue
            for call in p.rep.walk(expr):
                hit=decl_for(search.cat,caller,call)
                if not hit:
                    continue
                d,args=hit
                bound=dict(zip(d.params,[fs.replace(n,env) for n in args]))
                key=(d.key,tuple(bound.values()))
                if key in seen or any(len(v)>400 for v in bound.values()):
                    continue
                seen.add(key)
                body=project.spec.simple(d)
                if body is not None:
                    queue.append((d,body,bound,depth+1))
                else:
                    body=p.arg(d.node,"body")
                    # Keep let bindings together; display this definition only if it fits the local card.
                    if len(body.text)<=1200:
                        ctx=d.key+": "+fs.text(body)
                        rank=(False,len(fields&field_reads(body)),False,-depth-1,-len(ctx))
                        lines[ctx]=rank
        except ValueError:
            continue
    options=[]
    for line in sorted(lines,key=lambda t:lines[t],reverse=True):
        if sum(map(len,options))+len(line)<=1700:
            options.append(line)
        if len(options)==8:
            break
    return options


def unresolved(ids,passes,quota):
    """Bisect failing groups; keep untested arms open when the probe budget is exhausted."""
    pending=deque([tuple(ids)])
    opened=[]
    while pending:
        group=pending.popleft()
        if len(group)==1 or quota<=0:
            opened.extend(group)
            continue
        half=len(group)//2
        for part in (group[:half],group[half:]):
            if quota<=0:
                opened.extend(part)
                continue
            quota-=1
            if not passes(set(part)):
                pending.append(part)
    return opened
