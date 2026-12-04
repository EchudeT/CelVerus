"""Fill an LLM induction boundary with the library law for its receiver difference."""
import re
import interface_specialization as core

p,rel,cut=core.p,core.rel,core.cut


def method_call(node):
    n=p.unwrap(node)
    if n.type!="call_expression":
        return None
    f=p.arg(n,"function")
    if f.type!="field_expression":
        return None
    return (p.arg(f,"value").text.decode(),p.arg(f,"field").text.decode(),
            tuple(a.text.decode() for a in p.arg(n,"arguments").named_children))


def difference(n):
    sides=p.binary(p.unwrap(n),"==") or p.binary(p.unwrap(n),"=~=")
    if not sides:
        return None
    a,b=map(method_call,sides)
    if a and b and a[1:]==b[1:] and a[0]!=b[0]:
        return a[0],b[0],a[1],a[2]
    return None


def laws(search,method):
    for d in search.cat.decls:
        if d.mode!="proof" or d is search.target or not d.owner.startswith("Seq<") or "self" not in d.params:
            continue
        for q in p.clause(d.node,"ensures"):
            pair=p.binary(q,"==")
            if not pair:
                continue
            for side in pair:
                if term:=method_call(side):
                    if term[1]!=method:
                        continue
                    for direction,rx in (("front",r"\(?\s*seq!\[\s*(\w+)\s*\]\s*\+\s*self\s*\)?"),
                                         ("back",r"\(?\s*self\s*\+\s*seq!\[\s*(\w+)\s*\]\s*\)?")):
                        match=re.fullmatch(rx,term[0])
                        if match and set([*term[2],match[1],"self"])==set(d.params):
                            yield d,term[2],match[1],direction


def plans(search,answers):
    replies=[rel.lexical.edits(a,search.target) for a in answers]
    measures=list(dict.fromkeys(v["measure"] for v in replies if v.get("measure")))
    targets=[v for q in p.clause(search.target.node,"ensures") if (v:=difference(q))]
    if not targets or not measures:
        return
    for d in replies:
        if not d.get("plan") or search.target.name+"(" not in d["plan"]:
            continue
        src,block=cut.graft.parse_plan(rel.Plan(d["plan"]))
        if block is None or block.has_error:
            continue
        for assertion in p.rep.walk(block):
            if not assertion.type.startswith("assert_") or not assertion.named_children:
                continue
            cond=assertion.named_children[0]
            diff=difference(cond)
            if not diff or diff[2] not in {t[2] for t in targets}:
                continue
            a,b,method,args=diff
            for rule,formals,hole,direction in laws(search,method):
                e="("+a+")."+("first" if direction=="front" else "last")+"()"
                elm="seq!["+e+"]"
                sum_expr=elm+" + ("+b+")" if direction=="front" else "("+b+") + "+elm
                val=dict(zip(formals,args)); val[hole]=e
                arglist=", ".join(val[k] for k in rule.params if k!="self")
                apply="("+b+")."+rule.name+"("+arglist+");"
                intact="("+b+")."+method+"("+", ".join(args)+")"
                derivation="\n".join(["assert(("+a+").len() > 0);","assert(("+a+") =~= "+sum_expr+");",apply,
                                      "assert(Seq::empty() + "+intact+" =~= "+intact+");"])
                end=src[assertion.end_byte:block.end_byte-1].decode()
                start=src[block.start_byte+1:assertion.start_byte].decode()
                for target in targets:
                    lhs,rhs=target[:2]
                    neutral="assert(("+lhs+") =~= ("+rhs+"));"
                    for before in dict.fromkeys((start.replace("/*?*/",neutral),start.replace("/*?*/",""))):
                        text=before+"assert("+cond.text.decode()+") by {\n"+derivation+"\n}"+end.replace("/*?*/","")
                        for measure in dict.fromkeys([d.get("measure") or measures[0],*measures]):
                            yield "sequence_context",rel.Plan(text,measure)
