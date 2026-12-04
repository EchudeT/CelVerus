"""Bind a quantified premise to a goal by solving one local equation between observer arguments."""
from dataclasses import dataclass
import json
import re

import correlated_quantifiers as cq
import observation_inference as obs
import spec_projection

a,pre,arg,txt=obs.a,obs.pre,obs.arg,obs.txt


def clean(value):
    return re.sub(r"#\s*\[\s*trigger\s*\]\s*","",value)


def answer(request, card, slot):
    message="Fill the one missing "+slot+" in this local Verus proof. Return JSON with one string field "+slot+".\n"
    reply=request(message+json.dumps(card,ensure_ascii=False),"align_"+slot,90)
    try:
        obj=json.loads(reply.strip().removeprefix(chr(96)*3+"json").removesuffix(chr(96)*3).strip())
    except ValueError:
        return ""
    term=obj.get(slot) if isinstance(obj,dict) else None
    return term if obs.usable(term) and len(term)<=220 and not re.search(r"[{};#]|\b(?:proof|forall|exists|choose)\b",term) else ""


def atoms(text):
    root=a.logic.fs.node(clean(text))
    if root is None:
        return
    for n in a.walk(root):
        if n.type=="call_expression":
            name,values=pre.call_parts(n)
            if name and values:
                yield ("call",name),values
        elif n.type=="index_expression":
            yield ("index",),list(n.named_children)


def invert(search,node,binder,target,depth=0):
    node=cq.p.unwrap(node)
    if txt(node)==binder:
        return target,[]
    if depth>=3 or binder not in a.logic.words(txt(node)):
        return None
    if node.type=="call_expression":
        info=spec_projection.instance(search,search.target,node)
        if not info:
            return None
        decl,leaf,env=info
        name=search.cat.call_owner(decl,search.target)
        if not name:
            return None
        expanded=a.logic.fs.node(pre.substitute(leaf,env))
        if expanded is not None and (result:=invert(search,expanded,binder,target,depth+1)):
            return result[0],[name,*result[1]]
    op=txt(arg(node,"operator"))
    if node.type=="binary_expression" and op in ("+","-"):
        left,right=arg(node,"left"),arg(node,"right")
        x=binder in a.logic.words(txt(left))
        y=binder in a.logic.words(txt(right))
        if x!=y:
            if x:
                new="("+target+") "+("-" if op=="+" else "+")+" ("+txt(right)+")"
                return invert(search,left,binder,new,depth+1)
            new="("+target+") - ("+txt(left)+")" if op=="+" else "("+txt(left)+") - ("+target+")"
            return invert(search,right,binder,new,depth+1)
    return None


@dataclass
class Join:
    frame: object
    rule: object
    binder: str
    source: object
    target: str
    point: int
    term: str
    names: list
    rank: tuple

    def render(self,search,term,explicit):
        env={self.binder:term}
        guards=[clean(pre.substitute(g,env)) for g in self.rule.guards]
        post=clean(pre.substitute(self.rule.result,env))
        aligned=pre.substitute(self.source,env)
        steps=["reveal("+n+");" for n in dict.fromkeys(self.names)]
        if explicit:
            steps.extend("assert("+g+");" for g in guards)
            steps.append("assert(("+aligned+") == ("+self.target+"));")
        steps.append("assert("+post+");")
        code=self.frame.wrap("\n".join(steps))
        if search.target.mode=="exec":
            code="proof {\n"+code+"\n}"
        return (search.raw[:self.point]+("\n"+code+"\n").encode()+search.raw[self.point:]).decode()


def plans(search,verdict):
    _,failed=obs.output_goals(search,verdict)
    if not failed:
        return []
    body=arg(search.target.node,"body")
    stmts=[n for n in body.named_children if n.type not in a.SKIP]
    point=body.end_byte-1
    env={}
    if stmts and not stmts[-1].text.rstrip().endswith(b";"):
        tail=pre.unwrap_stmt(stmts[-1])
        if tail.type not in ("identifier","self","field_expression","integer_literal","boolean_literal"):
            return []
        point=stmts[-1].start_byte
        if name:=obs.origins.result_name(search.target):
            env[name]=txt(tail)
    roots=[txt(n) for n in a.j.clauses(search.target,"requires")]
    rows={}
    for rule in cq.positive(search,roots):
        if len(rule.bindings)!=1 or len(rule.result)>500:
            continue
        binder,=rule.bindings
        for q in failed[:3]:
            try:
                post=pre.substitute(q,env)
            except ValueError:
                continue
            for frame in cq.frames(search,[post]):
                if len(frame.goal)>420:
                    continue
                for head,src in atoms(rule.result):
                    for h,dst in atoms(frame.goal):
                        if head!=h or len(src)!=len(dst):
                            continue
                        aligned=[i for i,x in enumerate(src) if binder in a.logic.words(txt(x))]
                        if not aligned:
                            continue
                        fixed=[i for i in range(len(src)) if i not in aligned]
                        same=sum(cq.relation_key(txt(src[i]))==cq.relation_key(txt(dst[i])) for i in fixed)
                        if fixed and same==0:
                            continue
                        for i in aligned:
                            dest=txt(dst[i])
                            if frame.bind and not a.logic.words(dest)&frame.bind.keys():
                                continue
                            try:
                                result=invert(search,src[i],binder,dest)
                            except ValueError:
                                result=None
                            term,names=result if result else ("",[])
                            rank=(same==len(fixed),same,bool(term),-len(rule.guards))
                            key=(frame.prefix,frame.goal,rule.quantified,txt(src[i]),dest)
                            rows[key]=Join(frame,rule,binder,src[i],dest,point,term,names,rank)
    return sorted(rows.values(),key=lambda row:row.rank,reverse=True)[:3]


def run(search,verdict,check,request,rec):
    options=plans(search,verdict)
    if not options:
        return False
    trace=rec["alignment"]=dict(kind="quantified",pairs=len(options),program_terms=sum(bool(o.term) for o in options))
    for row in options[:2]:
        if not row.term:
            continue
        try:
            src=row.render(search,row.term,True)
        except ValueError:
            continue
        if check(src,["program","premise_index"]):
            rec["stage"]="program"
            return True
    row=options[0]
    info=dict(slot=row.rule.bindings,binders=row.frame.bind,equate=[txt(row.source),row.target],
              required=list(row.rule.guards)[:2],given=list(row.frame.guards)[:2],
              premise=clean(row.rule.result),goal=clean(row.frame.goal))
    term=answer(request,info,"term")
    trace["returned"]=bool(term)
    if term:
        for explicit in (True,False):
            try:
                src=row.render(search,term,explicit)
            except ValueError:
                continue
            if check(src,["model","premise_index"]):
                rec["stage"]="model"
                break
    return True
