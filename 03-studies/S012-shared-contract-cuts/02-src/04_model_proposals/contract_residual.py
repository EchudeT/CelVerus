"""Partially apply repository proof contracts using identical, in-scope entry premises."""
from itertools import islice, product
import json
import re

from contract_evidence import a, flat, words


def tokens(node):
    if node.type in ("line_comment","block_comment"):
        return ()
    if not node.children or node.type in ("string_literal","raw_string_literal","char_literal"):
        return (node.text,)
    return tuple(t for child in node.children for t in tokens(child))


def plans(search):
    d=search.target
    if d.mode!="proof":
        return []
    b=a.arg(d.node,"body")
    actual=[n for n in b.named_children if n.type not in ("line_comment","block_comment")]
    if actual and not (len(actual)==1 and tokens(actual[0])==(b"proof_from_false",b"(",b")")):
        return []
    entry={tokens(n):flat(n) for n in a.j.clauses(d,"requires")}
    goal=words(" ".join(flat(n) for n in a.j.clauses(d,"ensures")))
    options=[]
    for h in search.cat.decls:
        if h.library or h.mode!="proof" or h.key==d.key or h.module!=d.module:
            continue
        if h.owner and h.owner!=d.owner:
            continue
        known={k for k,v in h.params.items() if d.params.get(k)==v}
        holes=[k for k in h.params if k not in known]
        rem=[]
        matched=[]
        for n in a.j.clauses(h,"requires"):
            expression=tokens(n)
            if expression in entry and all(k.encode() not in expression for k in holes):
                matched.append(entry[expression])
            else:
                rem.append(flat(n))
        ens=[flat(n) for n in a.j.clauses(h,"ensures")]
        if not matched or not ens:
            continue
        head=next((flat(n) for n in h.node.named_children if n.type=="named_return_type"),h.result)
        card=dict(contract=h.key,arguments={k:h.params[k] for k in holes},matched=len(matched),
                  remaining=rem,produces=ens,result=head)
        score=len(goal & words(" ".join(ens)))/(len(rem)+1)**.5
        options.append((score,h,holes,card))
    return sorted(options,key=lambda v:(-v[0],-v[3]["matched"],v[1].key))


def packet(search):
    opts=plans(search)
    if not opts:
        return None
    decl=search.target
    card=dict(in_scope=decl.params,goal=[flat(n) for n in a.j.clauses(decl,"ensures")],
              result=decl.result,contracts=[])
    kept=[]
    for option in opts:
        item=option[3]
        if len(json.dumps(card,ensure_ascii=False))+len(json.dumps(item,ensure_ascii=False))<=3850:
            card["contracts"].append(item)
            kept.append(option)
    if not kept:
        return None
    residual=words(" ".join(s for x in kept for s in x[3]["remaining"]))
    entry=[flat(n) for n in a.j.clauses(decl,"requires")]
    card["entry_facts"]=[]
    for t in sorted(entry,key=lambda s:(-len(words(s)&residual),len(s))):
        if sum(map(len,card["entry_facts"]))+len(t)<=700:
            card["entry_facts"].append(t)
    guide=('Fill a single local Verus lemma application. The program supplies arguments already bound '
           'at entry. matched counts identical premises at these bindings. remaining lists every other premise. '
           'Select one contract by its zero-based index. For each missing argument give up to two Verus '
           'expressions. Write a short proof fragment around @call, which expands to that invocation. '
           'Its return value can bind a witness. A value-returning goal needs a final result expression. '
           'Return JSON {"contract":0,"arguments":{"parameter":["expression"]},"fragment":"... @call ..."} .\n')
    return kept,guide+json.dumps(card,ensure_ascii=False)


def candidates(search,opts,answer):
    try:
        obj=json.loads(re.sub(r"^`{3}(?:json)?\s*|\s*`{3}$","",answer.strip()))
        idx=obj["contract"]
        if type(idx)!=int or not 0<=idx<len(opts):
            return
        _,h,holes,_=opts[idx]
        args=obj["arguments"]
        fragment=obj["fragment"]
        if not isinstance(args,dict) or set(args)!=set(holes) or not isinstance(fragment,str) or len(fragment)>3200 or "@call" not in fragment:
            return
        values=[]
        for k in holes:
            arr=args[k]
            if not isinstance(arr,list):
                return
            choices=[s for s in arr[:2] if isinstance(s,str) and len(s)<=400 and a.logic.expression(s)]
            if not choices:
                return
            values.append(choices)
    except (KeyError,ValueError,TypeError):
        return
    body=a.arg(search.target.node,"body")
    for terms in islice(product(*values),8):
        env=dict(zip(holes,terms))
        bound=[env.get(k,k) for k in h.params if k!="self"]
        name=("self."+h.name if "self" in h.params else h.key)
        call=name+"("+", ".join(bound)+")"
        for src in (fragment.replace("@call",call),call+(";" if not search.target.result else "")):
            if not a.logic.clean_stmts(src) or re.search(r"\b(?:proof_from_false|uninterp|axiom|fn|ensures|requires|decreases_when|unsafe)\b|#\s*!?\[\s*(?:cfg|verifier)",src):
                continue
            yield (search.raw[:body.start_byte]+("{\n"+src+"\n}").encode()+search.raw[body.end_byte:]).decode()
