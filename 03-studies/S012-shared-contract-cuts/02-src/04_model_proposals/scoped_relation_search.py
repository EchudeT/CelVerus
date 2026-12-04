"""Compile goal scopes before synthesis; share model constraints across verified leaf obligations."""
from collections import Counter
from dataclasses import dataclass
import json
import re

import contract_residual as residual
import shared_relation_search as base
import trigger_preserving_factor as triggers
from contract_evidence import a, flat, words

j=base.j


@dataclass
class Space:
    routes: list
    headers: dict
    sites: dict
    goals: dict
    application: object = None


def declarations(view, query, shared):
    """Expand one dependency layer through specifications, then select by distinct evidence."""
    names=set(words(query))
    expanded=set(names)
    for d in view.cat.decls:
        if d.library or d.mode!="spec" or d.name not in names:
            continue
        body=a.arg(d.node,"body")
        if body is not None and (d.module==view.target.module or b"open" in d.node.text[:body.start_byte-d.node.start_byte].split()):
            expanded.update(words(flat(body)))
    choices=[]
    for d in view.cat.decls:
        if d is view.target or d.mode!="proof":
            continue
        if d.library and not (set(d.name.split("_")) & names):
            continue
        path=view.cat.call_owner(d,view.target)
        # Trait laws may be available on a field's element type rather than the enclosing Self.
        if not path and d.kind=="trait_item" and d.owner in expanded:
            path=d.owner+"::"+d.name
        if not path:
            continue
        pre,post=base.facts(d,"requires"),base.facts(d,"ensures")
        if not post:
            continue
        features=set().union(*(words(x) for x in post)) - set(d.params)
        if not features & expanded:
            continue
        forms=[("E"+str(shared.index(x))) if x in shared else x for x in pre]
        head=path+"("+", ".join(k+": "+v for k,v in d.params.items())+")"
        line=head+" requires "+", ".join(forms)+" ensures "+", ".join(post)
        if len(line)>2000:
            continue
        choices.append((features,path,line))
    freq=Counter(k for fs,_,_ in choices for k in fs)
    result=[]
    remaining=1850
    while remaining>0:
        fits=[v for v in choices if len(v[2])<=remaining]
        if not fits:
            break
        def rank(v):
            fs,path,line=v
            return (sum((3 if k in names else 1)/(1+freq[k])**.5 for k in fs&expanded)/max(1,len(fs))**.5,
                    -len(line),path)
        best=max(fits,key=rank)
        if not rank(best)[0]:
            break
        result.append(best[2])
        remaining-=len(best[2])
        choices.remove(best)
        if len(result)>=5:
            break
    return result


def local_context(view, query):
    root=view.target.node
    while root.parent:
        root=root.parent
    used=words(query)
    items=[]
    for n in a.walk(root):
        if n.type not in ("struct_item","enum_item","const_item","broadcast_group"):
            continue
        name=a.arg(n,"name")
        if name is None or flat(name) not in used:
            continue
        decl=n.parent if n.parent.type=="declaration_with_attrs" else n
        if n.type=="const_item" and re.search(rb"\bexternal(?:_body)?\b",decl.text[:n.start_byte-decl.start_byte]):
            line=flat(n).partition("=")[0]+" [external]"
        else:
            line=flat(decl)
        if len(line)<=900 and sum(map(len,items))+len(line)<=1200:
            items.append(line)
    return items


def packet(view):
    prompt, (routes,headers,sites)=base.packet(view)
    guide, payload=prompt.split("\n",1)
    card=json.loads(payload)
    entry=list(card["entry"].values())
    goals=card["ensures"]
    space=Space(routes,headers,sites,{"G"+str(i):s for i,s in enumerate(goals)})
    if view.target.mode=="proof" and view.target.result:
        application=residual.packet(view)
        if application:
            space.application=application[0]
            return application[1],space
    query=" ".join([*goals,card.get("control_flow",""),*view.target.params.values()])
    card["context"]=local_context(view,query)
    extra=declarations(view,query,entry)
    card["contracts"].extend(x for x in extra if x not in card["contracts"])
    if view.target.mode=="proof":
        card["obligations"]=space.goals
        del card["ensures"]
        card["owner"]=view.target.owner
        card["returns"]=view.target.result
        guide=('The program emits one assertion per goal G and introduces forall binders and implication guards. '
               'Supply a shared intermediate fact or helper chain, then zero or more local steps in the corresponding '
               'binder scopes. Return JSON {"before":"common proof statements","at":{"G0":"local proof statements"},'
               '"measure":"optional recursive decreases expression","finish":"optional result or final proof"}. '
               'before and finish run in function scope; at runs inside the specified assertion. The program '
               'enumerates combinations. You may recurse on a strictly smaller input. Use only Verus. Return JSON.')
    else:
        # Exclude points inside loop specifications and inside proof-only expressions.
        target=a.arg(view.target.node,"body")
        for key,site in list(sites.items()):
            node=target.descendant_for_byte_range(site.start,site.start)
            while node and node!=target:
                if node.type.endswith("_clause") or node.type in ("quantifier_expression","closure_expression"):
                    del sites[key]
                    del card["sites"][key]
                    break
                node=node.parent
        for key,site in sites.items():
            if site.kind=="value":
                card["sites"][key].append({"type":site.shape,"scope":site.scope})
            if site.goals and tuple(site.goals)!=tuple(goals) and site.kind=="before":
                card["sites"][key].append({"call_requires":[x for x in site.goals if len(x)<240][:2]})
    return guide+"\n"+json.dumps(card,ensure_ascii=False),space


def scaffold(view,space,before="",at=None,measure="",finish="",solver=False):
    at=at or {}
    if set(at)-set(space.goals) or not all(base.clean(s) for s in (before,finish,*at.values())):
        return
    if measure and not base.clean(measure,True):
        return
    steps=[before]
    for k,text in space.goals.items():
        local=at.get(k,"")
        head=triggers.quantified_head(text)
        if head:
            node=j.parse_formula(text)
            body=a.arg(node,"body")
            if solver and body is not None:
                op=a.arg(body,"operator")
                goal=a.arg(body,"right") if op is not None and op.text==b"==>" else body
                if any(token in goal.text for token in (b"<<",b">>",b" & ",b" | ")):
                    local+="\nassert("+flat(goal)+") by(bit_vector);"
            steps.append(head+"\n"+local+"\n}")
        else:
            n=j.parse_formula(text)
            op=a.arg(n,"operator") if n is not None else None
            if op is not None and op.text==b"==>":
                local="if "+flat(a.arg(n,"left"))+" {\n"+local+"\nassert("+flat(a.arg(n,"right"))+");\n}"
            steps.append("assert("+text+") by {\n"+local+"\n}")
    return a.logic.patch(view.raw,view.target,"\n".join([*steps,finish]),measure)


def automatic(view,state):
    if state.application is not None:
        return
    if view.target.mode=="proof" and not view.target.result:
        yield scaffold(view,state)
    yield from base.automatic(view,(state.routes,state.headers,state.sites))


def candidates(view,state,reply):
    if state.application is not None:
        yield from residual.candidates(view,state.application,reply)
        return
    if view.target.mode!="proof":
        yield from base.candidates(view,(state.routes,state.headers,state.sites),reply)
        return
    try:
        ans=json.loads(re.sub(r"^\x60{3}(?:json)?\s*|\s*\x60{3}$","",reply.strip()))
        at=ans.get("at",{})
        before=ans.get("before","")
        measure=ans.get("measure","")
        finish=ans.get("finish","")
        if not isinstance(at,dict) or not all(isinstance(v,str) for v in (before,measure,finish,*at.values())):
            return
        for common,parts,tail,solver in [(before,at,finish,False),(before,at,finish,True),
                                         (before,{},finish,False),("",at,finish,False)]:
            src=scaffold(view,state,common,parts,measure,tail,solver)
            if src:
                yield src
        if base.clean(before) and base.clean(finish) and (not measure or base.clean(measure,True)):
            yield a.logic.patch(view.raw,view.target,before+"\n"+finish,measure)
    except (TypeError,ValueError,KeyError,AttributeError):
        return


def repairs(view, src, check):
    """Only rewrite inserted proof syntax and let the full verifier validate each repair."""
    errors=" ".join(check["errors"])
    if "Self is not supported in reveal/hide" in errors and re.fullmatch(r"\w+",view.target.owner):
        start=view.target.node.start_byte
        end=len(src.encode())-(len(view.raw)-view.target.node.end_byte)
        raw=src.encode()
        fragment=raw[start:end].decode()
        value=re.sub(r"(\b(?:reveal|hide|reveal_with_fuel)\s*\(\s*)Self::",
                     lambda m:m[1]+view.target.owner+"::",fragment)
        if value!=fragment:
            yield (raw[:start]+value.encode()+raw[end:]).decode()
