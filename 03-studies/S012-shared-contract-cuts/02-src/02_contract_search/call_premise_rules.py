"""Retrieve and ground repository proof contracts against an instantiated callee premise."""
from dataclasses import dataclass

import premise_join as join
import call_premises as cp

a = cp.a


@dataclass
class Option:
    signature: str
    conclusion: str
    premises: tuple
    call: str


def receiver_match(pattern,goal,variables):
    """Recover a callable receiver when the observed property agrees but an argument differs."""
    if pattern.type!="call_expression" or goal.type!="call_expression":
        return None
    left,right=cp.arg(pattern,"function"),cp.arg(goal,"function")
    if left is None or right is None or left.type!="field_expression" or right.type!="field_expression":
        return None
    if cp.txt(cp.arg(left,"field"))!=cp.txt(cp.arg(right,"field")):
        return None
    receiver,actual=cp.arg(left,"value"),cp.arg(right,"value")
    # Require a structured receiver, e.g. domain(x).contains(v), so a
    # coincidental common final method name is insufficient.
    if receiver is None or actual is None or receiver.type!="call_expression":
        return None
    return join.unify(receiver,actual,variables,{})


def options(search, demand, facts, *, producer_facts=()):
    goal = join.j.parse_formula(demand.actual)
    if goal is None:
        return []
    relevant = a.logic.words(demand.actual) - {"self","old","int","usize","as","is"}
    bank = join.table(join.Fact(f) for f in [*facts, *producer_facts])
    rows = []
    for decl in search.cat.rules:
        if decl.library or decl is search.target:
            continue
        owner = search.cat.call_owner(decl,search.target)
        if not owner:
            continue
        for rule in join.rules(decl):
            post = a.txt(rule.post)
            shared = relevant & a.logic.words(post)
            if not shared:
                continue
            seed = join.unify(rule.post,goal,rule.variables,{})
            exact = seed is not None
            if seed is None:
                seed = receiver_match(rule.post,goal,rule.variables)
            call = ""
            same_head = join.j.form(rule.post)[0] == join.j.form(goal)[0]
            if seed is not None or (producer_facts and same_head):
                for env,used in join.joins(rule,seed or {},bank):
                    if seed is None and not any(f.text in producer_facts for f in used):
                        continue
                    if decl.params.keys()<=env.keys():
                        call = join.call(search.cat,search.target,rule,env)
                        break
            # Keep guarded quantified conclusions associated with their antecedents.
            # Unbound arguments stay formal on the card, never in an emitted call.
            premises = tuple(a.txt(n) for n in rule.pre)
            if len(post)>550 or sum(map(len,premises))>950:
                continue
            sig = owner+"("+", ".join(k+": "+t for k,t in decl.params.items())+")"
            rank = (not bool(call),not exact,seed is None,-len(shared),len(post)+sum(map(len,premises)),sig)
            rows.append((rank,Option(sig,post,premises,call)))
    rows.sort(key=lambda row:row[0])
    result = []
    seen = set()
    for _,option in rows:
        if option.signature not in seen:
            seen.add(option.signature)
            result.append(option)
        if len(result)==3:
            break
    return result
