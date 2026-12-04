"""Give the model one gap in an instantiated loop precondition and enumerate typed bindings."""
from itertools import islice, product
import json
import re

import loop_call_preconditions as pre
import loop_obligations as loops

a=pre.a


def supporting_facts(search, h, need):
    seeds=a.logic.words(need.header)
    facts=[pre.txt(n) for n in a.j.clauses(search.target,"requires") if len(n.text)<=300]
    # Facts used as frame candidates are rechecked at the loop head by Verus.
    written={pre.txt(pre.arg(n,"left")) for n in loops.own_nodes(pre.arg(h.loop,"body"))
             if n.type in ("assignment_expression","compound_assignment_expr")}
    ranked=sorted((f for f in facts if seeds & a.logic.words(f) and not written & a.logic.words(f)),
                  key=lambda f:(-len(seeds & a.logic.words(f)),len(f)))
    return list(dict.fromkeys(ranked))[:3]


def conjuncts(n):
    if n.type in ("big_and_expression","big_and_block"):
        for c in n.named_children:
            if c.type not in a.SKIP:
                yield from conjuncts(c)
    elif pre.txt(pre.arg(n,"operator"))=="&&":
        yield from conjuncts(pre.arg(n,"left"))
        yield from conjuncts(pre.arg(n,"right"))
    else:
        yield n


def definition_fact(search, need, scope, *, roots=None):
    """Specialize a positive conjunct of a visible definition at a typed loop operand."""
    target=need.next_requirement or need.header
    members=set(re.findall(r"\.\s*(\w+)",target))
    if roots is None:
        roots=[pre.txt(n) for n in a.j.clauses(search.target,"requires") if len(n.text)<=300]
    queue=[(r,r,0) for r in roots]
    known=set()
    best=None
    for root,raw,depth in queue:
        if (root,raw) in known or len(known)>=28:
            continue
        known.add((root,raw))
        n=a.logic.fs.node(raw)
        if n is None or n.type!="call_expression":
            continue
        name,vs=pre.call_parts(n)
        ds=[d for d in search.cat.byname.get(name,()) if d.mode=="spec" and not d.library and len(d.params)==len(vs)]
        if len(ds)!=1:
            continue
        d=ds[0]
        if d.module!=search.target.module and not re.search(rb"\bopen\s+spec\s+fn\b",d.node.text[:250]):
            continue
        block=pre.arg(d.node,"body")
        body=[c for c in block.named_children if c.type not in a.SKIP] if block else []
        if len(body)!=1:
            continue
        outer=dict(zip(d.params,map(pre.txt,vs)))
        for clause in conjuncts(body[0]):
            env=dict(outer)
            if clause.type=="quantifier_expression":
                if not clause.text.lstrip().startswith(b"forall"):
                    continue
                params=next((c for c in clause.named_children if c.type=="closure_parameters"),None)
                binds=a.j.sr.parameters(params) if params else {}
                if len(binds)!=1:
                    continue
                k,ty=next(iter(binds.items()))
                choices=[v for v,t in scope.items() if t==ty and v in a.logic.words(need.header)]
                if len(choices)!=1:
                    continue
                env[k]=choices[0]
                clause=pre.arg(clause,"body") or clause.named_children[-1]
            cond=None
            if pre.txt(pre.arg(clause,"operator"))=="==>":
                cond,clause=pre.arg(clause,"left"),pre.arg(clause,"right")
            for term in conjuncts(clause):
                try:
                    text=pre.substitute(term,env)
                    fact="("+pre.substitute(cond,env)+") ==> ("+text+")" if cond is not None else text
                except ValueError:
                    continue
                if cond is None and term.type=="call_expression" and depth<2:
                    queue.append((root,text,depth+1))
                if len(fact)>550 or not a.logic.words(text)&scope.keys():
                    continue
                observed=set(re.findall(r"\.\s*(\w+)",text))
                rank=(len(members&observed),len(observed),-len(fact))
                if rank[0]>=2 and (best is None or rank>best[0]):
                    best=(rank,{"of":root,"clause":fact})
    return best[1] if best else None


def build(search,h,need,scope,status,meaning):
    if status["entry"] in ("open","not_discharged"):
        phase="entry"
    elif status["step"] in ("open","not_discharged"):
        phase="step"
    elif status["entry"]!="proved":
        phase="entry"
    else:
        phase="step" if status["step"]!="proved" else "use"
    read=need.next_requirement if phase=="step" and need.next_requirement else need.header
    facts=supporting_facts(search,h,need)
    if meaning:
        facts=[meaning["of"],*facts]
    facts=list(dict.fromkeys(facts))[:2]
    context=[read,need.header,*facts,h.guard]
    words=a.logic.words(" ".join(context))
    if meaning:
        words.update(a.logic.words(meaning["clause"]))
    names=[k for k,t in scope.items() if t and k in words]
    names.sort(key=lambda k:(k not in a.logic.words(read),k not in a.logic.words(need.header),k))
    terms={f"T{i}":(k,scope[k]) for i,k in enumerate(names[:7])}
    aliases={name:k for k,(name,_) in terms.items()}
    next_terms={}
    for name,value in need.successors.items():
        if len(terms)==8 or name not in aliases or value not in read:
            continue
        label=f"T{len(terms)}"
        terms[label]=(value,scope[name])
        next_terms[value]=label
    if not terms or len(read)>650:
        return None,{}
    def alias(text):
        for value,label in sorted(next_terms.items(),key=lambda v:-len(v[0])):
            text=text.replace(value,label)
        return re.sub(r"\b[A-Za-z_]\w*\b",lambda m:aliases.get(m[0],m[0]),text)
    card=dict(check=phase, operands={k:{"source":v,"type":t} for k,(v,t) in terms.items()},
              caller_facts=list(map(alias,facts)), loop_guard=alias(h.guard), need=alias(read))
    if phase=="step" and need.next_requirement:
        card["at_iteration_start"]=alias(need.header)
    if phase=="use":
        card["callee_requires"]=alias(need.actual)
    if meaning:
        card["definition"]={k:alias(v) for k,v in meaning.items()}
    prompt=('Supply one loop-header relation connecting these facts to the unmet obligation. '
            'Use the displayed T operands. An optional ?T operand lets the program try other displayed terms '
            'of exactly that type. Use Verus syntax. Return JSON {"relation":"one Boolean expression"}.\n'
            +json.dumps(card,ensure_ascii=False))
    return (prompt,terms) if len(prompt)<=2500 else (None,{})


def instantiate(reply,terms,prompt):
    try:
        obj=json.loads(re.sub(r"^\x60\x60\x60(?:json)?\s*|\s*\x60\x60\x60$","",reply.strip()))
    except ValueError:
        return
    expr=obj.get("relation") if isinstance(obj,dict) else None
    if not isinstance(expr,str) or len(expr)>500 or not expr.strip() or any(x in expr for x in (";","{","}","#","//","/*")):
        return
    used=re.findall(r"\bT\d+\b",expr)
    if not used or not set(used)<=terms.keys():
        return
    allowed=a.logic.words(prompt)|{"int","nat","true","false","is","Some","None","len","dom","contains","as"}
    if a.logic.words(expr)-allowed or re.search(r"\b(?:assume|admit|arbitrary|axiom|external|proof_from_false)\b",expr):
        return
    holes=list(dict.fromkeys(re.findall(r"\?(T\d+)\b",expr)))
    choices=[[terms[k][0],*[v for v,t in terms.values() if t==terms[k][1] and v!=terms[k][0]]] for k in holes]
    for vals in islice(product(*choices),8):
        env=dict(zip(holes,vals))
        def bind(m):
            k=m[2]
            term=env[k] if m[1] else terms[k][0]
            return term if pre.IDENT.fullmatch(term) else "("+term+")"
        result=re.sub(r"(\??)\b(T\d+)\b",bind,expr)
        if a.logic.expression(result):
            yield result
