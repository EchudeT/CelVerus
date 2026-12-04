"""Transport positive quantified facts across a recursive edge or through a focused specification."""
from dataclasses import dataclass
import re

import obligation_factor as a
import trigger_preserving_factor as exact

p,fs,sr,j=a.p,a.fs,a.sr,a.j


def subst(text,env):
    n=fs.node(text)
    if n is None:
        raise ValueError("unsupported expression")
    return a.rec.app.subst(n,env)


def claim(s):
    return "assert(("+s+"));"


def forall(bind,body,inner):
    binder=", ".join(k+(": "+v if v else "") for k,v in bind.items())
    return "assert forall |"+binder+"| "+body+" by {\n"+inner+"\n}"


@dataclass
class Boundary:
    frame:object
    operations:list
    facts:list
    goal:str
    scope:dict
    context:list
    induction:object=None
    prompt:str=""


def matched(t,env,context):
    target=j.normalized(subst(t,env))
    return any(j.normalized(v)==target for v in context)


def observers(focus,facts,binds,givens):
    """Specialize positive premise heads at corresponding observers with matching declared sorts."""
    allfacts=[]
    choices=[]
    for fact in facts[:8]:
        if len(fact)>800:
            continue
        root=focus.shape(fact)
        node=root
        env={}
        used=set()
        chain=[]
        for _ in range(7):
            if node["kind"]=="forall":
                for name,ty in node["bind"].items():
                    opts=[n for n,v in binds.items() if n not in used and ty and ty==v]
                    if not opts:
                        break
                    env[name]=opts[0]
                    used.add(opts[0])
                else:
                    node=node["child"]
                    chain.append(subst(node["expr"],env))
                    continue
                break
            if node["kind"]=="implies" and matched(node["guard"],env,[*givens,*allfacts,*chain]):
                node=node["child"]
                chain.append(subst(node["expr"],env))
                continue
            break
        allfacts.extend(chain)
        if node["kind"]=="exists" and len(node["bind"])==1:
            name,ty=next(iter(node["bind"].items()))
            choices.append((name,ty,subst(node["body"],env),chain))
    return a.distinct(allfacts),choices


def focused(cat,t,f):
    focus=fs.Focus(cat,t)
    focus.used.update(sr.words(" ".join([f.post,*f.facts])))
    node=focus.shape(f.goal)
    if node["kind"]!="forall":
        return None
    ops=[]
    environment=dict(f.scope)
    introduced={}
    givens=list(f.facts)
    context=[]
    for _ in range(9):
        kind=node["kind"]
        if kind=="forall":
            if node["bind"].keys()&environment.keys():
                return None
            ops.append(("forall",node["bind"],node["body"]))
            introduced.update(node["bind"])
            environment.update(node["bind"])
            node=node["child"]
        elif kind=="implies":
            ops.append(("if",node["guard"]))
            givens.append(node["guard"])
            node=node["child"]
        elif kind=="exists":
            facts,choices=observers(focus,f.facts,introduced,givens)
            if len(node["bind"])!=1:
                break
            w,ty=next(iter(node["bind"].items()))
            candidates=[v for v in choices if v[1]==ty and ty]
            if not candidates:
                break
            n,_,body,chain=candidates[0]
            term=subst(body,{n:w})
            ops.append(("witness",w,ty,term,chain,node["body"]))
            givens.append(term)
            environment[w]=ty
            introduced[w]=ty
            node=node["child"]
        elif kind=="atom":
            reduced=focus.reduce(node["expr"])
            sides=p.binary(reduced,"||") if reduced is not None else None
            if not sides:
                break
            left,right=map(fs.text,sides)
            sub=focus.shape(left)
            if sub["kind"]!="forall":
                break
            guard="!("+right+")"
            ops.append(("if",guard))
            givens.append(guard)
            node=sub
        else:
            break
    if not introduced:
        return None
    context,_=observers(focus,f.facts,introduced,givens)
    return Boundary(f,ops,givens,node["expr"],environment,context)


def recursive(cat,t,f):
    root=fs.node(f.goal)
    sides=p.binary(root,"<==>") if root is not None else None
    if not sides or not f.induction:
        return None
    focus=fs.Focus(cat,t)
    for prop,other in (sides,sides[::-1]):
        shape=focus.shape(fs.text(prop))
        if shape["kind"]!="forall" or len(shape["bind"])!=1 or shape["child"]["kind"]!="implies":
            continue
        n,ty=next(iter(shape["bind"].items()))
        pre=shape["child"]["guard"]
        atom=shape["child"]["child"]["expr"]
        for edge in f.induction:
            var,nxt,_,guard=edge
            nn=fs.node(nxt)
            if nn is None or not (ap:=a.rec.induction.spec_application(nn)):
                continue
            _,arguments,method=ap
            pivots=arguments[1:] if method else arguments
            pivots=[fs.text(v) for v in pivots if fs.text(v)!=var]
            if len(pivots)!=1 or var not in sr.words(fs.text(prop)):
                continue
            pivot=pivots[0]
            state={var:nxt}
            old=fs.text(prop)
            new=subst(old,state)
            gp,atom_new=subst(pre,state),subst(atom,state)
            pivot_atom=subst(atom,{n:pivot})
            universal=lambda g,h:g+" implies ("+h+")"
            # The uniform case is transported pointwise, while the exceptional index is explicit.
            forward=forall({n:ty},universal(gp,atom_new),
                           "if "+n+" != ("+pivot+") { "+claim(pre)+" "+claim(atom)+" }")
            backward=forall({n:ty},universal(pre,atom),
                            "if "+n+" != ("+pivot+") { "+claim(gp)+" "+claim(atom_new)+" }")
            relation="("+old+") <==> (("+new+") && ("+pivot_atom+"))"
            right=fs.text(other)
            remaining="("+right+") <==> (("+subst(right,state)+") && ("+pivot_atom+"))"
            prefix=("assert("+relation+") by {\nif "+old+" {\n"+forward+"\n}\n"+
                    "if ("+new+") && ("+pivot_atom+") {\n"+backward+"\n}\n}")
            return Boundary(f,[("if",guard)],[*f.facts,guard,relation],remaining,f.scope,[prefix],edge)
    return None


def build(cat,t,frames):
    if t is None:
        return None
    cat=j.visible_transport.Catalog(cat)
    for f in frames:
        try:
            b=recursive(cat,t,f) or focused(cat,t,f)
        except (ValueError,RecursionError):
            continue
        if b is None:
            continue
        facts=b.facts if b.induction else [*b.facts,*b.context]
        facts=sorted(a.distinct(facts),key=lambda v:(-len(sr.words(v)&sr.words(b.goal)),len(v)))
        lines=["Give Verus ghost statements that establish ONE local obligation. Return a single rust code fence. The enclosing quantified binders, branches, witness choices and recursive call are already generated.",
               "Scope "+", ".join(k+(": "+v if v else "") for k,v in b.scope.items()),"Local goal "+b.goal]
        for v in facts[:10]:
            if len(v)<620:
                lines.append("Given "+v)
        # Short, complete local specifications keep only declarations reachable from this obligation.
        ranked=a.proof_defs(cat,t,b.goal,facts)
        for d,path in ranked[:4]:
            h=a.header(d)
            if len(h)<650 and sum(map(len,lines))+len(h)<3400:
                lines.append("Available "+h)
        for d,_,_ in f.definitions:
            v=a.header(d)+" "+fs.text(p.arg(d.node,"body"))
            if len(v)<660 and sum(map(len,lines))+len(v)<4600 and v not in lines:
                lines.append(v)
        b.prompt="\n".join(lines)
        return b
    return None


def compile(b,inner,include_support):
    if b.induction:
        content="\n".join([*b.context,inner,claim(b.goal)]) if include_support else inner+"\n"+claim(b.goal)
    else:
        support=[claim(v) for v in b.context if len(v)<600] if include_support else []
        content="\n".join([*support,inner,claim(b.goal)])
    for op in reversed(b.operations):
        if op[0]=="if":
            content="if "+op[1]+" {\n"+content+"\n}"
        elif op[0]=="forall":
            content=forall(op[1],op[2],content)
        elif op[0]=="witness":
            _,name,ty,formula,chain,goal=op
            content="\n".join([*(claim(v) for v in chain),"let "+name+": "+ty+" = choose |"+name+": "+ty+"| "+formula+";",
                               claim(formula),content,claim(goal)])
    if b.induction:
        return a.induction(b.frame,b.induction,content,[])
    return a.wrap(b.frame.bind,b.frame.guards,b.frame.goal,content)


def plans(b,model):
    if not b:
        return []
    return a.distinct(compile(b,inner,support) for inner in ["",*model] for support in (True,False))
