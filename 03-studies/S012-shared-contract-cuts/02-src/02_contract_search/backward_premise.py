"""Work backwards through a grounded contract and an optional producer of its premise."""
from collections import defaultdict
from itertools import islice,product
import re

from binding_closure import TermTypes
from premise_join import atoms, joins, rules, table, Fact, unify, j


def orientations(node):
    for op in ("==","<==>","<","<=",">",">="):
        pair=j.p.binary(node,op)
        if pair:
            lhs,rhs=pair
            yield lhs,op,rhs
            yield rhs,{"<":">",">":"<","<=":">=",">=":"<="}.get(op,op),lhs
            return


def anchored(node,variables):
    return any(t.type in ("call_expression","field_expression","index_expression","integer_literal")
               for t in j.subterms(node)) and j.fs.text(node) not in variables


class Consumers:
    def __init__(self,cat):
        self.cat=cat
        self.index=defaultdict(list)
        for d in cat.rules:
            for r in rules(d):
                forms=[(r.post,None,None)]
                forms.extend(orientations(r.post))
                for anchor,op,other in forms:
                    if anchored(anchor,r.variables):
                        self.index[j.form(anchor,r.variables)[0]].append((r,anchor,op,other))

    def match(self,target,goal,bank,known,types):
        found={}
        forms=[(goal,None,None),*orientations(goal)]
        for lhs,cmp,rhs in forms:
            for rule,anchor,op,other in self.index.get(j.form(lhs)[0],()):
                d=rule.decl
                path=self.cat.call_owner(d,target)
                if not path or (cmp is None)!=(op is None) or d.generics.keys()-target.generics.keys():
                    continue
                if op and op not in ("==","<==>",cmp):
                    continue
                seed=unify(anchor,lhs,rule.variables,{})
                if seed is None:
                    continue
                if "self" in d.params:
                    path=d.name
                if d.generics:
                    path+="::<"+", ".join(d.generics)+">"
                for env,_ in joins(rule,seed,bank)[:6]:
                    domains=[[env[k]] if k in env else [v for v,t in target.params.items() if t==ty]
                             for k,ty in d.params.items()]
                    for values in islice(product(*domains),6):
                        mapping={**env,**dict(zip(d.params,values))}
                        if set(rule.variables)-mapping.keys():
                            continue
                        if any(v in types and types[v] and types[v]!=ty and {types[v],ty}!={"int","nat"}
                               for (k,ty),v in zip(d.params.items(),values)):
                            continue
                        try:
                            needs=[j.fs.replace(pre,mapping) for pre in rule.pre]
                            if other is not None:
                                val=j.fs.replace(other,mapping)
                                tail=j.fs.text(rhs)
                                if j.normalized(val)!=j.form(rhs):
                                    # lhs op val, val bridge tail entails lhs cmp tail.
                                    bridge=cmp if op in ("==","<==>") else {"<":"<=",">":">="}.get(cmp,cmp)
                                    needs.append("("+val+") "+bridge+" ("+tail+")")
                        except ValueError:
                            continue
                        needs=tuple(dict.fromkeys(x for x in needs if j.normalized(x) not in known))
                        if len(needs)>4 or any(len(x)>650 or j.normalized(x)==j.form(goal) for x in needs):
                            continue
                        call=j.ct.induction.branch.call_text(path,d.params,mapping)
                        found[(call,needs)]=(len(needs),int(op is not None),d.library,d.module!=target.module,len(call))
        return sorted(found,key=found.get)[:8]


def plans(index,d):
    goals=atoms(j.clauses(d,"ensures"))
    pres=atoms(j.clauses(d,"requires"))
    known={j.form(x) for x in pres}
    bank=table([Fact(j.fs.text(x)) for x in pres])
    typer=TermTypes(index.cat,d)
    types={j.fs.text(n):typer.infer(j.fs.text(n),d.params) for g in (*goals,*pres) for n in j.subterms(g)}
    choices=[index.match(d,g,bank,known,types) for g in goals]
    out={}
    for i,opts in enumerate(choices):
        other=[cs[0][0] for k,cs in enumerate(choices) if k!=i and cs and not cs[0][1]]
        for call,needs in opts:
            variants=[((),needs)]
            for need in needs:
                node=j.parse_formula(need)
                if node is None:
                    continue
                for producer,missing in index.match(d,node,bank,known,types)[:3]:
                    if producer!=call:
                        variants.append(((producer,),tuple(dict.fromkeys([*(x for x in needs if x!=need),*missing]))))
            for prefix,missing in variants:
                calls=tuple(dict.fromkeys([*other,*prefix,call]))
                if len(missing)>3 or len(calls)>5:
                    continue
                item=(calls,missing)
                out[item]=(len(missing),-len(other),len(prefix),sum(map(len,missing)),sum(map(len,calls)))
    ordered=sorted(out,key=out.get)
    closed=[k for k in ordered if not k[1]][:1]
    residual=[k for k in ordered if k[1]][:2]
    return [dict(calls=calls,gaps=gaps) for calls,gaps in (*closed,*residual)]
