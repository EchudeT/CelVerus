"""Ground proof declarations named in a read request and expose their missing premises."""
from itertools import islice, product
import re

from clause_coverage import features
from contract_repair_dialogue import FORBIDDEN, a
from repository_derivation import join

j=join.j


def read_names(answers):
    names=[]
    for answer in answers:
        section=a.logic.sections(answer).get("read","")
        if not section.strip():
            return []
        names.extend(re.findall(r"\b[A-Za-z_]\w*\b",section))
    return list(dict.fromkeys(names))


def options(repo,target,names):
    cat=repo.catalog
    goals=join.atoms(j.clauses(target,"ensures"))
    pres=join.atoms(j.clauses(target,"requires"))
    if not goals:
        return []
    bank=join.table([join.Fact(j.fs.text(p)) for p in pres])
    known={j.form(p) for p in pres}
    ranked={}
    for name in names:
        for d in cat.byname.get(name,()):
            if d is target or d.mode!="proof" or d.result or len(d.params)>6:
                continue
            path=cat.call_owner(d,target)
            if not path or d.generics.keys()-target.generics.keys():
                continue
            if "self" in d.params:
                path=d.name
            if d.generics:
                path+="::<"+", ".join(d.generics)+">"
            params=list(d.params)
            for rule in join.rules(d):
                seeds=[{}]
                for goal in goals:
                    env=join.unify(rule.post,goal,rule.variables,{})
                    if env is not None:
                        seeds.insert(0,env)
                for seed in seeds:
                    for env,_ in join.joins(rule,seed,bank)[:6]:
                        domains=[[env[k]] if k in env else sorted(
                            (x for x,ty in target.params.items() if ty==d.params[k]),
                            key=lambda x:(x!=k,x)) for k in params]
                        for values in islice(product(*domains),8):
                            bindings={**env,**dict(zip(params,values))}
                            if set(rule.variables)-bindings.keys():
                                continue
                            try:
                                post=j.fs.replace(rule.post,bindings)
                                needs=[j.fs.replace(n,bindings) for n in rule.pre]
                            except ValueError:
                                continue
                            needs=[x for x in needs if j.normalized(x) not in known]
                            call=j.ct.induction.branch.call_text(path,params,bindings)
                            if len(post)>1100 or len(call)>380:
                                continue
                            idx=max(range(len(goals)),key=lambda i:(
                                j.normalized(post)==j.form(goals[i]),len(features([rule.post])&features([goals[i]]))))
                            rank=(j.normalized(post)!=j.form(goals[idx]),-len(features([rule.post])&features([goals[idx]])),
                                  len(needs),names.index(name),-sum(k==v for k,v in bindings.items()),len(call))
                            item=dict(call=call,post=post,needs=needs,goal=j.fs.text(goals[idx]))
                            if call not in ranked or rank<ranked[call][0]:
                                ranked[call]=(rank,item)
    return [item for _,item in sorted(ranked.values(),key=lambda pair:pair[0])[:4]]


def proposal(answer,menu):
    sections=a.logic.sections(answer)
    ids=sections.get("calls","").strip().split()
    if not ids or len(ids)>4 or any(not re.fullmatch(r"[0-3]",i) or int(i)>=len(menu) for i in ids):
        return None
    relation=sections.get("relation","").strip()
    if not relation or not a.logic.expression(relation) or FORBIDDEN.search(relation):
        return None
    parts=[sections.get("before","").strip(),*(menu[int(i)]["call"] for i in ids),
           sections.get("after","").strip(),"assert("+relation+");"]
    fragment="\n".join(part for part in parts if part)
    if FORBIDDEN.search(fragment) or a.logic.clean_stmts(fragment) is None:
        return None
    return "{\n"+fragment+"\n}"
