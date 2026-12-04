"""Bounded backward proof search over scoped contract interfaces."""
from collections import Counter,defaultdict
from itertools import islice,product
import re

import path_induction as p
import witness_index as w
from witness_arithmetic import arith_plan
from witness_native import save

MAX_PLANS=4
MAX_BINDINGS=8
MAX_GAPS=4
MATCH_CAP=1000


def local_nodes(n):
    yield n
    if n.type in w.QUANT or n.type in ('block','closure_parameters') or p.call(n)[0] in ('old','final'):
        return
    for c in n.named_children:
        if c.type not in ('arguments','parenthesized_expression','attribute_expression'):
            # Descend through expression operands, excluding field names,
            # namespace components, type arguments and function positions.
            if n.type=='call_expression' and c==p.arg(n,'function'):
                if c.type=='field_expression':
                    yield from local_nodes(p.arg(c,'value'))
                continue
            if n.type=='field_expression' and c==p.arg(n,'field'):
                continue
            if n.type=='type_cast_expression' and c!=p.arg(n,'value'):
                continue
            if c.type.endswith('attribute_item') or c.type in ('type_identifier','primitive_type'):
                continue
        yield from local_nodes(c)


def interface(d):
    kinds=[]
    for n in p.clause(d.node,'ensures'):
        body,quant=w.outer(n)
        names={**d.params,**quant}
        e=w.term(body,names)
        req=[w.term(q,names) for q in p.clause(d.node,'requires')]
        if e[0]=='==>':
            req.append(e[1])
            e=e[2]
        kinds.append((e,req))
    return kinds


def features(t):
    return {x[0] for x in w.walkterm(t) if len(x)>1 and not x[0].startswith('as:')}


def typ(term,t,cat):
    head=term[0]
    if head.startswith('as:'):
        return head[3:]
    if len(term)==1 and head in t.params:
        return t.params[head]
    if head.isdigit():
        return '{integer}'
    if head.startswith(('fn:','.')):
        name=head.removeprefix('fn:').rsplit('::',1)[-1].lstrip('.')
        ts={d.result for d in cat.byname.get(name,()) if not d.library and d.result}
        if len(ts)==1:
            return ts.pop()
    if head in ('+','-','*','/','%') and len(term)==3:
        return typ(term[1],t,cat)
    return None


def compatible(actual,needed,call,d,t):
    if needed=='Self':
        needed=call.split('::')[0] if d.kind=='trait_item' else (t.owner if t.owner!=d.owner else 'Self')
    if needed in d.generics and needed not in t.generics:
        return actual is not None
    if actual=='{integer}':
        return needed in ('int','nat','usize','u64','u32','u8','i32','i64')
    return actual==needed


def method_call(d,target,path,env,terms):
    if d.generics:
        if set(d.generics)<=set(target.generics):
            path+='::<'+', '.join(d.generics)+'>'
        elif any(not any(re.search(r'\b'+v+r'\b',ty) for ty in d.params.values()) for v in d.generics):
            return None
    args=[]
    for formal in d.params:
        v=env[formal]
        if v not in terms:
            return None
        args.append(terms[v])
    return path+'('+', '.join(args)+');'


class Screen:
    def __init__(self,cat):
        self.cat=cat
        self.by_head=defaultdict(list)
        self.formulas={}
        for d in cat.rules:
            self.formulas[d]=interface(d)
            for e,req in self.formulas[d]:
                variants=[(e,0)]
                variants.extend((sub,1) for sub in w.walkterm(e) if sub!=e and len(sub)>1)
                for pattern,partial in dict.fromkeys(variants):
                    self.by_head[pattern[0]].append((d,pattern,req,partial))

    def target(self,meta):
        cat=self.cat
        t=cat.target_by_pos[meta['file'],meta['line'],meta['name']]
        vis={d:path for d in cat.rules if (path:=cat.call_owner(d,t)) is not None}
        pre=[w.term(n,alias=cat.alias) for n in p.clause(t.node,'requires')]
        goals=[w.term(n,alias=cat.alias) for n in p.clause(t.node,'ensures')]
        terms={(v,):v for v in t.params}
        for n in [*p.clause(t.node,'requires'),*p.clause(t.node,'ensures')]:
            for c in local_nodes(n):
                if c.type in ('identifier','integer_literal','call_expression','binary_expression','field_expression',
                              'type_cast_expression','index_expression','self','unary_expression'):
                    terms.setdefault(w.term(c,alias=cat.alias),w.flat(c))
        origins={key:typ(key,t,cat) for key in terms}
        axioms=[(d,path) for d,path in vis.items() if not d.library and d.kind=='trait_item' and not d.params
                and d.node.type=='function_signature_item' and not d.generics and not p.clause(d.node,'requires')]
        axiom_lines=list(dict.fromkeys(path+'();' for d,path in axioms))
        rootset=set(goals)
        pre_set=set(pre)
        demands=list(dict.fromkeys([*goals,*(s for goal in goals for s in w.walkterm(goal) if len(s)>1)]))
        ranked={}
        gaps={}
        complete_calls={}
        hits=0
        binding_capped=False
        for demand in demands:
            for d,pattern,requires,partial in self.by_head.get(demand[0],()):
                if d not in vis or d is t or not d.params or len(d.params)>5:
                    continue
                if d.kind=='impl_item' and 'self' in d.params:
                    continue
                env={}
                if not w.unify(pattern,demand,env):
                    continue
                # Only local, scoped concrete terms can be passed at this position.
                if any(v not in terms or (origins[v] is not None and not compatible(origins[v],d.params[k],vis[d],d,t))
                       for k,v in env.items() if k in d.params):
                    continue
                hits+=1
                if hits>MATCH_CAP:
                    break
                missing=[k for k in d.params if k not in env]
                pools=[[v for v in terms if compatible(origins[v],d.params[k],vis[d],d,t)] for k in missing]
                space=1
                for pool in pools:
                    space*=len(pool)
                quality=10*(not partial)+5*(demand in rootset)+min(w.weight(pattern),10)
                if missing:
                    priority=(int(demand in rootset),int(not partial),w.weight(pattern),int(not d.library))
                    key=(d.key,tuple(missing))
                    gap=dict(rule=d.key,matched=w.show(demand),conclusion_fragment=w.show(pattern),
                             whole_conclusion=not bool(partial),bound={k:w.show(v) for k,v in env.items() if k in d.params},
                             slots=[dict(name=k,type=d.params[k],local_terms=[w.show(v) for v in pool]) for k,pool in zip(missing,pools)],
                             binding_count=space,requires=[w.show(w.substitute(q,env)) for q in requires])
                    if key not in gaps or priority>gaps[key][0]:
                        gaps[key]=priority,gap
                binding_capped |= space>MAX_BINDINGS
                for vals in islice(product(*pools),MAX_BINDINGS):
                    binding={**env,**dict(zip(missing,vals))}
                    cmd=method_call(d,t,vis[d],binding,terms)
                    if not cmd:
                        continue
                    need=[w.substitute(x,binding) for x in requires]
                    known=sum(n in pre_set for n in need)
                    score=quality+3*known-4*(len(need)-known)-len(missing)
                    ranked[cmd]=max(score,ranked.get(cmd,-999))
                    for con,_ in self.formulas[d]:
                        post=w.substitute(con,binding)
                        if not any(x[0].startswith('$') for x in w.walkterm(post)):
                            complete_calls.setdefault(post,[]).append((cmd,need))
            if hits>MATCH_CAP:
                break
        # Exact two-step backward chaining. Also match the earlier premise
        # against rules never activated by the original target head.
        def prove(g,depth,trail):
            if g in pre_set:
                return []
            if not depth or g in trail:
                return None
            choices=list(complete_calls.get(g,()))
            for d,pat,req,partial in self.by_head.get(g[0],()):
                if partial or d not in vis or not d.params or 'self' in d.params:
                    continue
                env={}
                if w.unify(pat,g,env) and all(k in env and env[k] in terms for k in d.params):
                    cmd=method_call(d,t,vis[d],env,terms)
                    if cmd:
                        choices.append((cmd,[w.substitute(q,env) for q in req]))
            for cmd,need in sorted(choices,key=lambda c:(len(c[1]),c[0])):
                parts=[prove(x,depth-1,trail|{g}) for x in need]
                if all(z is not None for z in parts):
                    return list(dict.fromkeys([a for z in parts for a in z]+[cmd]))
            return None
        proofs=[prove(g,2,set()) for g in goals]
        plans=[]
        def add(kind,lines):
            if lines:
                body='{\n'+'\n'.join(dict.fromkeys(lines))+'\n}'
                if not any(v['body']==body for v in plans):
                    plans.append(dict(kind=kind,body=body))
        arithmetic=arith_plan(cat,t,vis,terms)
        if arithmetic:
            plans.append(arithmetic)
        if goals and all(x is not None for x in proofs):
            add('backward_chain',[cmd for group in proofs for cmd in group])
        add('visible_trait_laws',axiom_lines)
        top=sorted(ranked,key=lambda cmd:(-ranked[cmd],len(cmd),cmd))
        for cmd in top[:2]:
            add('contract_match',[*axiom_lines,cmd])
        if len(top)>1:
            add('combined_matches',[*axiom_lines,*top[:3]])
        blocked=[]
        for n in p.clause(t.node,'ensures'):
            blocked.extend(sorted({c.type for c in p.rep.walk(n) if c.type in w.QUANT or c.type=='block'}))
        return dict(id=meta['id'],file=t.file,name=t.name,requires=[w.flat(n) for n in p.clause(t.node,'requires')],
                    ensures=[w.flat(n) for n in p.clause(t.node,'ensures')],scoped_terms=len(terms),
                    available_project=sum(not d.library for d in vis),available_vstd=sum(d.library for d in vis),
                    binder_boundaries=sorted(set(blocked)),match_cap_reached=hits>MATCH_CAP,
                    binding_cap_reached=binding_capped,plan_cap_reached=len(plans)>MAX_PLANS or len(top)>3,
                    plans=plans[:MAX_PLANS],matched_calls=len(top),
                    gaps=[g for _,g in sorted(gaps.values(),key=lambda pair:pair[0],reverse=True)[:MAX_GAPS]])


def main():
    for repo in ('mathspec','cortenmm'):
        cat=w.Catalog(repo)
        search=Screen(cat)
        rows=[search.target(t) for t in cat.tasks]
        save(repo+'-search',rows)
        print(repo,dict(declarations=len(cat.decls),vstd=sum(d.library for d in cat.rules),
                        planned=sum(bool(r['plans']) for r in rows),gaps=sum(bool(r['gaps']) for r in rows)),flush=True)


if __name__=='__main__':
    main()
