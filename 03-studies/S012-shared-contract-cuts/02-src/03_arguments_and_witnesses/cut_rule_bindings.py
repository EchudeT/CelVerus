"""Index proof consequences at a local goal and enumerate typed argument choices from its syntax."""
from collections import Counter
from dataclasses import dataclass
from itertools import islice, product
from math import log1p
import json
import re

import model_cut_interface as cut

p = cut.parser
OPERATORS = re.compile(r"<==>|==>|=~=|===|==|!=|<=|>=|&&|\|\||<<|>>|[%*/+\-<>&|]")
TERM_NODES = {"identifier","self","integer_literal","call_expression","field_expression","index_expression",
              "binary_expression","type_cast_expression","reference_expression","unary_expression"}


def features(text):
    return cut.rel.symbols(text) | {"op:"+m for m in OPERATORS.findall(text)}


@dataclass
class Rule:
    path: str
    params: dict
    conditions: str
    ensures: str
    score: float


def rule_menu(search, c):
    focus = features(c.relation)
    available = features(c.context.split(cut.SLOT)[0]+" "+" ".join(n.text.decode()
                         for n in p.clause(search.target.node,"requires")))
    table = []
    counts = Counter()
    for d in search.cat.decls:
        if d is search.target or d.mode!="proof" or len(d.params)>5:
            continue
        path = search.cat.call_owner(d,search.target)
        if not path:
            continue
        post = ", ".join(n.text.decode() for n in p.clause(d.node,"ensures"))
        if not post:
            continue
        sig = features(post)
        counts.update(sig)
        if focus & sig:
            pre = ", ".join(n.text.decode() for n in p.clause(d.node,"requires"))
            if len(post)+len(pre)+len(path)<730:
                table.append((path,d.params,pre,post,sig))
    def weight(k):
        return log1p(len(search.cat.decls)/(1+counts[k]))
    rules=[]
    for path,params,pre,post,sig in table:
        overlap = sum(weight(k) for k in sorted(focus & sig))
        score=overlap/(1+sum(weight(k) for k in sorted(sig))**.5)
        score+=.15*sum(weight(k) for k in sorted(features(pre)&available))/(1+len(params))
        rules.append(Rule(path,params,pre,post,score))
    return sorted(rules,key=lambda r:(-r.score,len(r.ensures),r.path))[:4]


def terms(search,c):
    head = c.relation+" {}" if c.relation.startswith("assert forall") else "assert("+c.relation+");"
    plan=cut.rel.Plan(c.context.split(cut.SLOT)[0]+"\n"+head)
    _,body=cut.graft.parse_plan(plan)
    if body is None or body.has_error:
        return []
    result=[]
    for n in p.rep.walk(body):
        if n.type not in TERM_NODES or n.parent is None or p.arg(n.parent,"function")==n:
            continue
        if n.type=="binary_expression" and p.arg(n,"operator").text not in (b"+",b"-",b"*",b"/",b"%",b"<<",b">>"):
            continue
        txt=n.text.decode().strip()
        if len(txt)>125 or txt.startswith("assert") or txt in result:
            continue
        result.append(txt)
    return list(dict.fromkeys([*search.target.params,*result]))[:24]


def question(search,c,rules,values):
    parts=[cut.card(search,c)]
    if not parts[0] or not rules:
        return None
    # Replace the proof-writing instruction. Keep precisely the same local relation.
    parts[0]=parts[0].split("\n",1)[1]
    parts.extend("R"+str(i)+" "+r.path+"("+", ".join(f"{k}: {t}" for k,t in r.params.items())+
                 ") "+("requires "+r.conditions+" " if r.conditions else "")+"ensures "+r.ensures
                 for i,r in enumerate(rules))
    return "\n".join(["Select up to two lemma applications to derive the local goal in the supplied order. "
            'Return JSON [[rule_number,[argument_term_numbers]]]. Use null for a position the compiler should enumerate.',
            *parts,"Terms: "+"; ".join(str(i)+"="+v for i,v in enumerate(values))])


def bindings(reply,rules,values):
    text=re.sub(r"^\s*~~~(?:json)?\s*|\s*~~~\s*$","",reply.replace(chr(96)*3,"~~~"))
    try:
        slots=json.loads(text)
    except (ValueError,TypeError):
        return []
    if not isinstance(slots,list) or not 1<=len(slots)<=2:
        return []
    if any(not isinstance(a,list) or len(a)!=2 or type(a[0])!=int or not 0<=a[0]<len(rules)
           or not isinstance(a[1],list) or len(a[1])!=len(rules[a[0]].params)
           or any(v is not None and (type(v)!=int or not 0<=v<len(values)) for v in a[1]) for a in slots):
        return []
    return slots


def expand(search,rules,values,slots,limit=12):
    bodies=[]
    for idx,binding in slots:
        rule=rules[idx]
        choices=[]
        for (name,typ),chosen in zip(rule.params.items(),binding):
            ordered=sorted(values,key=lambda t:(t!=name,search.target.params.get(t)!=typ,len(t),t))
            choices.append([values[chosen]] if chosen is not None else ordered[:3])
        calls=[]
        for args in islice(product(*choices),limit):
            if "self" in rule.params:
                method=rule.path.split("::")[-1]
                calls.append("("+args[0]+")."+method+"("+", ".join(args[1:])+");")
            else:
                calls.append(rule.path+"("+", ".join(args)+");")
        bodies.append(calls)
    for combo in islice(product(*bodies),limit):
        yield "\n".join(combo)
