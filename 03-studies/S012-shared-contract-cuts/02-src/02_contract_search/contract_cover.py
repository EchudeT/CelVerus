"""Compile model-bound conditional contracts into a cover of independently checked intervals."""
from itertools import permutations
from math import prod
import operator
import re

import model_cut_interface as cut

p, rel = cut.parser, cut.rel
word = cut.graft.word
SCALARS = word.rel.engine.finite.SCALARS
OPS = {"+":operator.add,"-":operator.sub,"*":operator.mul,"/":operator.floordiv,"%":operator.mod,
       ">>":operator.rshift,"<<":operator.lshift,"&":operator.and_,"|":operator.or_,"^":operator.xor}


def number(node, constants):
    node=p.unwrap(node)
    if node.type=="identifier":
        return constants[node.text.decode()]
    if node.type=="integer_literal":
        digits=re.sub(r"(?:usize|isize|nat|int|[ui]\d+)$","",node.text.decode()).replace("_","")
        return int(digits,0)
    if node.type=="type_cast_expression":
        return number(p.arg(node,"value"),constants)
    if node.type=="binary_expression":
        op=p.arg(node,"operator").text.decode()
        l=number(p.arg(node,"left"),constants)
        r=number(p.arg(node,"right"),constants)
        if op in ("<<",">>") and not 0<=r<=63:
            raise ValueError("shift out of range")
        result=OPS[op](l,r)
        if abs(result).bit_length()>128:
            raise ValueError("constant out of range")
        return result
    raise ValueError("symbolic expression")


def literals(search):
    constants={}
    for key,n in word.common.constants(search).items():
        value=next((p.arg(q,"value") for q in n.named_children if q.type=="const_assign_or_spec"),None)
        if value is None:
            continue
        try:
            constants[key]=number(value,constants)
        except (ValueError,KeyError,ArithmeticError):
            pass
    return constants


def texts(node,kind):
    return [x.text.decode() for x in p.clause(node,kind)]


def calls(search,answers):
    pool={}
    for i,answer in enumerate(answers):
        d=rel.lexical.edits(answer,search.target)
        for k in ("plan","rust","step","derive","use","base","after"):
            if not d.get(k):
                continue
            _,body=cut.graft.parse_plan(rel.Plan(d[k].replace("/*?*/","")))
            if body is None:
                continue
            for n in p.rep.walk(body):
                if n.type!="call_expression":
                    continue
                fn=p.arg(n,"function")
                if fn.type not in ("identifier","scoped_identifier"):
                    continue
                name=fn.text.decode().split("::")[-1]
                args=tuple(x.text.decode() for x in p.arg(n,"arguments").named_children)
                ds=[v for v in search.cat.byname.get(name,()) if not v.library and v.mode=="proof"
                    and v is not search.target and len(v.params)==len(args)]
                if len(ds)==1:
                    path=search.cat.call_owner(ds[0],search.target)
                    if path:
                        pool.setdefault((path,args),(ds[0],i))
    return pool


def spec_support(search, roots):
    queue=list(roots)
    used=set()
    reveal=[]
    while queue and len(used)<80:
        name=queue.pop(0)
        if name in used:
            continue
        used.add(name)
        definitions=[d for d in search.cat.byname.get(name,()) if d.mode=="spec"]
        for d in ([d for d in definitions if not d.library] or definitions):
            if d.mode!="spec":
                continue
            body=p.arg(d.node,"body")
            path=search.cat.call_owner(d,search.target)
            if not path or body is None:
                continue
            if b"opaque" in d.node.parent.text[:d.node.start_byte-d.node.parent.start_byte]:
                reveal.append("reveal("+path+");")
            if not d.library:
                queue.extend(sorted(rel.symbols(body.text.decode())-used))
    return list(dict.fromkeys(reveal))


def complete_calls(search,pool):
    lines=[]
    for (path,args),(decl,_) in pool.items():
        if all(not rel.words(re.sub(r"\bas\s+(?:int|nat|usize|u64)\b","",a))-
               (set(search.target.params)|set(search.cat.byname)) for a in args):
            lines.append(path+"("+", ".join(args)+");")
    return lines


def arithmetic(search,pool,constants):
    goals=p.clause(search.target.node,"ensures")
    for goal in goals:
        eq=p.binary(goal,"==")
        if not eq:
            continue
        for lhs,rhs in (eq,eq[::-1]):
            for op in ("/","%"):
                lr=p.binary(p.unwrap(lhs),op)
                if not lr:
                    continue
                dividend,divisor=(x.text.decode() for x in lr)
                q=rhs.text.decode()
                visible=complete_calls(search,pool)
                ahead="\n".join(visible)
                if op=="/" and visible:
                    # Expose a common product in both the imported consequence and the library lemma.
                    code=(f"let a = ({dividend}) as int;\nlet b = ({divisor}) as int;\nlet c = ({q}) as int;\n"
                          "assert(a == b*c);\nvstd::arithmetic::div_mod::lemma_div_multiples_vanish(c,b);")
                    yield "cancel_model",rel.Plan(ahead+"\n"+code)
                if op=="%" and q.strip()=="0":
                    # Specialize closed source constants, leaving the symbolic factor universally quantified.
                    mentions=set(rel.words(dividend+" "+divisor))
                    for name in list(mentions):
                        for d in search.cat.byname.get(name,()):
                            if not d.library and d.mode=="spec":
                                mentions.update(rel.words(d.node.text.decode()))
                    known=[f"assert({k} == {v}) by (compute);" for k,v in constants.items() if k in mentions]
                    if known:
                        yield "ground_modulus",rel.Plan("\n".join([*known,ahead,"assert("+goal.text.decode()+");"]))


def range_contract(decl):
    params=list(decl.params)
    for post in p.clause(decl.node,"ensures"):
        implication=p.binary(post,"==>")
        if not implication:
            continue
        pred,conclusion=map(p.unwrap,implication)
        if pred.type!="call_expression" or conclusion.type!="quantifier_expression":
            continue
        matrix=p.arg(conclusion,"body")
        guarded=p.binary(matrix,"==>") if matrix else None
        if not guarded:
            continue
        guard,consequence=guarded
        axes=[]
        for n in p.rep.walk(guard):
            if upper:=p.binary(n,"<"):
                lower=p.binary(upper[0],"<=")
                if lower and lower[0].text.decode() in params and upper[1].text.decode() in params:
                    axes.append((params.index(lower[0].text.decode()),params.index(upper[1].text.decode()),
                                 lower[1].text.decode()))
        if axes and len(axes)<=2 and len({i for lo,hi,_ in axes for i in (lo,hi)})==2*len(axes):
            yield pred,axes,consequence


def compile_cover(search,pool,constants):
    local=[k for k,v in search.target.params.items() if v in SCALARS]
    for (path,args),(decl,_) in pool.items():
        for pred,axes,consequence in range_contract(decl):
            if len(local)<len(axes):
                continue
            try:
                bounds=tuple((number(rel.j.fs.parse_formula(args[a]),constants),
                              number(rel.j.fs.parse_formula(args[b]),constants)) for a,b,_ in axes)
            except (KeyError,ValueError,ArithmeticError,AttributeError):
                continue
            if any(lo<0 or hi<=lo for lo,hi in bounds) or prod(hi-lo for lo,hi in bounds)>200000:
                continue
            name=p.arg(pred,"function").text.decode()
            root=search.cat.byname.get(name,())
            if not any(d.mode=="spec" and not d.library for d in root):
                continue
            steps=[]
            for _,_,var in axes:
                m=re.search(r"\b"+re.escape(var)+r"\s*%\s*(\d+)\s*==\s*0",pred.parent.text.decode())
                steps.append(max(1,int(m[1])) if m else 1)
            endings=sorted(permutations(local,len(axes)),key=lambda ns:sum(n!=v for n,(_,_,v) in zip(ns,axes)))
            for bound_names in endings[:2]:
                replacements=dict(zip([v for _,_,v in axes],bound_names))
                # Ground terms with explicit triggers even if the target mentions only another consequent.
                triggers=[]
                for trigger in re.findall(r"#\[trigger\]\s*(\w+\s*\([^()]*\))",consequence.text.decode()):
                    triggers.append("assert("+re.sub(r"\b\w+\b",lambda m:
                        "("+replacements[m[0]]+" as int)" if m[0] in replacements else m[0],trigger)+");")
                inst=rel.j.fs.replace(consequence,{k:"("+v+" as int)" for k,v in replacements.items()})
                inst=inst.replace("#[trigger]", "").strip()
                setup=spec_support(search,[name])
                for tile in (64,16,192):
                    leaf_count=0
                    def emit(box):
                        nonlocal leaf_count
                        sizes=[(hi-lo+st-1)//st for (lo,hi),st in zip(box,steps)]
                        if max(sizes)>tile or prod(sizes)>tile*3:
                            i=max(range(len(sizes)),key=lambda ix:sizes[ix])
                            lo,hi=box[i]
                            mid=lo+(sizes[i]//2)*steps[i]
                            if lo<mid<hi:
                                a=list(box);b=list(box)
                                a[i]=(lo,mid);b[i]=(mid,hi)
                                return "if ("+bound_names[i]+" as int) < "+str(mid)+" {\n"+emit(a)+"\n} else {\n"+emit(b)+"\n}"
                        leaf_count+=1
                        if leaf_count>512:
                            raise ValueError("tile limit")
                        vals=list(args)
                        for (a,b,_),(lo,hi) in zip(axes,box):
                            vals[a],vals[b]=str(lo),str(hi)
                        cond=rel.j.fs.replace(pred,dict(zip(decl.params,vals)))
                        return "\n".join(["assert("+cond+") by (compute);",path+"("+", ".join(vals)+");",
                                          *triggers,"assert("+inst+");"])
                    try:
                        code=emit(bounds)
                    except ValueError:
                        continue
                    yield "interval_contract",rel.Plan("\n".join([*setup,code]))
