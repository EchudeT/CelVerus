"""Construct finite domains of local witnesses and specialize reachable quantified contracts."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import islice, product
import re

import premise_closure as previous
import substitution_space as joins
from local_cut_search import expr

t, f, fs, p = previous.trial, previous.f, previous.fs, previous.p
sr = f.sr
NUM = {'int','nat','usize','u64','u32','u16','u8'}
GENERIC = {'contains','dom','value','len','wf','is_Some','unwrap','self','true','false'}


def tokens(code):
    return set(re.findall(r'[A-Za-z_]\w*',code)) - GENERIC


def scopes(node):
    if node is None or node.type in sr.BINDERS or node.type in sr.COMMENTS:
        return
    yield node
    for child in node.named_children:
        if node.type=='call_expression' and child==p.arg(node,'function'):
            if child.type=='field_expression':
                yield from scopes(p.arg(child,'value'))
        else:
            yield from scopes(child)


def key(code):
    return re.sub(r'\s+','',code).replace(',)',')')


class TermTypes(previous.observations.Types):
    def __init__(self,cat,target):
        super().__init__(cat,target)
        self.owner=target.owner
        self.views={}
        for d in cat.decls:
            if d.library or d.mode!='spec' or d.name!='view':
                continue
            root,args=previous.observations.type_parts(d.owner)
            self.views.setdefault(root,[]).append((args,d.result))

    def infer(self,raw,env,depth=0):
        if depth>12:
            return ''
        n=fs.node(raw)
        if n is None:
            return ''
        code=fs.text(n)
        ty=env.get(code,'')
        if code=='self':
            ty=self.owner or ty
        if ty:
            return ty
        if n.type=='integer_literal':
            return 'int'
        if n.type=='type_cast_expression':
            return fs.text(p.arg(n,'type'))
        if n.type=='reference_expression':
            return self.infer(fs.text(p.arg(n,'value')),env,depth+1)
        if n.type in ('field_expression','view_expression','index_expression','call_expression'):
            if n.type=='call_expression':
                fn=p.arg(n,'function')
                if fn.type!='field_expression':
                    return super().infer(raw,env,depth)
                owner_node=p.arg(fn,'value')
                name=fs.text(p.arg(fn,'field'))
            elif n.type=='index_expression':
                owner_node=n.named_children[0]
                name='[]'
            else:
                owner_node=p.arg(n,'value')
                name='@' if n.type=='view_expression' else fs.text(p.arg(n,'field'))
            if owner_node is None:
                return ''
            owner=self.infer(fs.text(owner_node),env,depth+1).lstrip('&').strip()
            root,args=previous.observations.type_parts(owner)
            if name=='@' and len(self.views.get(root,()))==1:
                formal,out=self.views[root][0]
                return sr.substitute(out,dict(zip(formal,args)))
            if name=='[]' and args and root in ('Seq','Map','IMap'):
                return args[-1]
            if name in ('len','index_of','count'):
                return 'int' if name=='index_of' else 'nat'
            if n.type=='call_expression' and name in ('unwrap','value','choose','first','last') and args:
                return args[0]
            if name=='dom' and args and root in ('Map','IMap'):
                return 'Set<'+args[0]+'>'
            if n.type=='field_expression':
                return dict(self.members(owner)).get(name,'')
            methods=[d.result for d in self.cat.byname.get(name,()) if not d.library
                     and d.result and previous.observations.type_parts(d.owner)[0]==root]
            if len(set(methods))==1:
                return methods[0].lstrip('&').strip()
        return super().infer(raw,env,depth)


def compatible(a,b):
    return not a or not b or a==b or {a,b}<={'int','nat'}


def obligations(space,types,fac):
    """Give an equality pointwise witnesses; give a disjunction the negated sibling assumption."""
    scope={**space['params'],**fac['bind']}
    focus=fs.node(fac['goal'])
    if focus is None:
        return [(fac,())]
    left_right=next((v for op in ('==','=~=','===') if (v:=p.binary(focus,op))),None)
    if left_right:
        a,b=map(fs.text,left_right)
        ty=types.infer(a,scope) or types.infer(b,scope)
        if not ty and re.search(r'\bSet\s*(?:::.*)?::empty|Set::empty',a+' '+b):
            ty='Set<?>'
        head,args=previous.observations.type_parts(ty)
        if args and head in ('Map','Set','Seq'):
            used=sr.words(' '.join([*scope,fac['goal'],*fac['guards']]))
            x=next(v for n in range(100) if (v:='join_key'+str(n)) not in used)
            typ='int' if head=='Seq' else args[0].replace('?','')
            def part(goal,guards,bound=True):
                return dict(goal=goal,bind={**fac['bind'],**({x:typ} if bound else {})},guards=fac['guards']+guards),()
            if head=='Seq':
                parts=[part('('+a+').len() == ('+b+').len()',[],False),
                       part('('+a+')['+x+'] == ('+b+')['+x+']',['0 <= '+x+' < ('+a+').len()'])]
            else:
                domain='.dom()' if head=='Map' else ''
                l='('+a+')'+domain+'.contains('+x+')'
                r='('+b+')'+domain+'.contains('+x+')'
                parts=[part(r,[l]),part(l,[r])]
                if head=='Map':
                    parts.append(part('('+a+')['+x+'] == ('+b+')['+x+']',[l]))
            return parts
    choice=p.binary(focus,'||')
    if choice:
        a,b=map(fs.text,choice)
        if (right:=fs.node(b)) is not None and right.type=='quantifier_expression' and right.text.startswith(b'exists'):
            return [(dict(fac,guards=fac['guards']+['!('+a+')'],goal=b),())]
    return [(fac,())]


def ordered_rules(rules,fac,pre):
    goal=tokens(fac['goal'])
    known=tokens(' '.join(fac['guards']+pre))
    docs=[tokens(q.formula()) for q in rules]
    freq=Counter(a for doc in docs for a in doc)
    def weight(words):
        return sum(1/(freq[w]**0.5) for w in sorted(words) if w in freq)
    primary=sorted(range(len(rules)),key=lambda i:(-weight(docs[i]&goal),i))
    frontier=set().union(*(docs[i] for i in primary[:3]))
    ranked=sorted(primary,key=lambda i:(-(4*weight(docs[i]&goal)+weight(docs[i]&frontier)+
                                          .5*weight(docs[i]&known)),i))
    return [rules[i] for i in ranked[:32]]


def local_values(forms,scope,types):
    values=dict(scope)
    for code in forms:
        for n in scopes(fs.node(f.clean(code))):
            if n.type not in ('field_expression','index_expression','call_expression','type_cast_expression','view_expression'):
                continue
            term=fs.text(n)
            if len(term)>210 or term in values or not sr.words(term)&set(scope):
                continue
            ty=types.infer(term,scope)
            if ty and ty!='bool':
                values[term]=ty
            if len(values)>=52:
                break
    return values


def lift_projections(rules,values,scope,types):
    """Lift repository accessors into the caller only through already bound, typed inputs."""
    pool=dict(values)
    seeds=list(scope.items())
    for q in rules[:14]:
        for n in scopes(fs.node(q.formula())):
            if n.type not in ('field_expression','index_expression','call_expression'):
                continue
            raw=fs.text(n)
            free=[k for k in q.bind if k in sr.words(raw)]
            if len(free)!=1 or len(raw)>165:
                continue
            k=free[0]
            ty=types.infer(raw,{**scope,**q.bind})
            if not ty or ty not in set(q.bind.values())|set(scope.values())|NUM:
                continue
            for v,vt in seeds:
                if compatible(vt,q.bind[k]):
                    pool.setdefault(sr.substitute(raw,{k:v}),ty)
            if len(pool)>=84:
                return pool
    return pool


def instances(rules,domain,fac,selected=''):
    # Anchored assignments are enumerated first. No string from a benchmark ID participates.
    base=[]
    for i,q in enumerate(rules):
        if not q.bind:
            continue
        slots=[]
        for k,ty in q.bind.items():
            vals=[v for v,vt in domain.items() if compatible(vt,ty)]
            vals.sort(key=lambda v:(v!=selected,v not in fac['goal'],len(v),v))
            slots.append(vals[:8])
        guard=f.clean(q.antecedent)
        claim=f.clean(q.conclusion)
        for args in islice(product(*slots),64):
            if selected and selected not in args:
                continue
            env={k:'('+v+')' for k,v in zip(q.bind,args)}
            a=sr.substitute(guard,env)
            b=sr.substitute(claim,env)
            prop=('('+a+') ==> ' if a else '')+'('+b+')'
            if len(prop)>2200:
                continue
            score=(len(set(args)&set(fac['bind']))+sum(v in fac['goal'] for v in set(args)), len(set(args)),-len(prop))
            base.append((i,score,prop,q.path))
    rows=defaultdict(list)
    for i,score,prop,path in base:
        rows[i].append((score,prop,path))
    for bucket in rows.values():
        bucket.sort(key=lambda v:(v[0],v[1]),reverse=True)
    return [rows[i][depth][1:] for depth in range(64) for i in sorted(rows) if depth<len(rows[i])]


def question(fac,scope,choices,hints):
    if len(choices)<2:
        return None
    lines=['Pick up to two witness terms to instantiate related contracts for this ONE goal. '
           'Reply {"pick":[0,1]} or {"pick":[0],"term":"one expression over the variables"}.',
           'Goal '+fac['goal']]
    if fac['guards']:
        lines.append('Under '+f.conjunction(fac['guards'])[:270])
    lines.append('Variables '+', '.join(k+':'+v for k,v in scope.items())[:320])
    if hints:
        lines.append('Available relation '+hints[0][:310])
    lines+=['T'+str(i)+' '+v for i,v in enumerate(choices)]
    q='\n'.join(lines)
    return q if len(q)<=1650 else None


def cardinality_basis(fac,scope,types):
    # If an endpoint is read at a position, make its membership in the supplying collection explicit.
    lines=previous.access_evidence(fac,scope,types)
    for form in [fac['goal'],*fac['guards']]:
        for n in scopes(fs.node(form)):
            if n.type!='index_expression':
                continue
            container,index=map(fs.text,n.named_children)
            ty=types.infer(container,scope)
            if ty.startswith('Map<'):
                lines.append('if ('+container+').dom().contains('+index+') { assert(('+container+').contains_pair('+index+', ('+container+')['+index+'])); }')
    return list(dict.fromkeys(lines))


def prepare(cat,target,masked=False):
    space=f.build(cat,target,masked=masked)
    if not space:
        return None
    rules=sr.positive_scopes(cat,target,'requires',max_depth=9,max_nodes=1500,max_scopes=80)
    types=TermTypes(cat,target)
    leaves=[];bridges=[]
    for root in space['factors']:
        parts=obligations(space,types,root)
        if len(parts)>1:
            n=fs.node(root['goal'])
            a,b=next(pair for op in ('==','=~=','===') if (pair:=p.binary(n,op)))
            bridges.append(f.wrap(dict(root,goal='('+fs.text(a)+') =~= ('+fs.text(b)+')'),''))
        for fac,_ in parts:
            fac={k:fac[k] for k in ('goal','bind','guards')}
            fac['trigger']=f.trigger(fac)
            scope={**space['params'],**fac['bind']}
            ranked=ordered_rules(rules,fac,space['pre'])
            vals=local_values([fac['goal'],*fac['guards'],*space['pre']],scope,types)
            for x in ['0','1']:
                vals.setdefault(x,'int')
            pool=lift_projections(ranked,vals,scope,types)
            # Retain distinct computed objects for the ambiguous binder slots.
            typs={ty for q in ranked for ty in q.bind.values()}
            choices=[v for v,ty in pool.items() if v not in scope and v not in ('0','1') and any(compatible(ty,k) for k in typs)]
            choices.sort(key=lambda v:(v not in fac['goal'],not bool(sr.words(v)&fac['bind'].keys()),-len(tokens(v)&tokens(fac['goal'])),len(v),v))
            choices=list(dict.fromkeys([*choices[:5],*(v for v,ty in scope.items() if ty in typs)]))[:6]
            leaves.append(dict(fac=fac,scope=scope,domain=pool,options=choices,
                               rules=[dict(bind=q.bind,antecedent=q.antecedent,conclusion=q.conclusion,path=q.path) for q in ranked],
                               access=cardinality_basis(fac,scope,types),
                               question=question(fac,scope,choices,[q.formula() for q in ranked])))
    if not any(v['rules'] for v in leaves):
        return None
    return dict(space=space,leaves=leaves[:14],bridges=bridges)


def decode(leaf,reply):
    if not isinstance(reply,dict):
        return []
    ids=reply.get('pick',[])
    terms=[leaf['options'][i] for i in ids[:2] if type(i) is int and 0<=i<len(leaf['options'])] if isinstance(ids,list) else []
    new=expr(reply.get('term'))
    if new and sr.words(new)&leaf['scope'].keys() and len(new)<=160 and fs.node(new) is not None:
        terms.append(new)
    return list(dict.fromkeys(terms))[:2]


def code(leaf,selected,width):
    fac=leaf['fac']
    rules=[sr.Quant(**row) for row in leaf['rules']]
    domain=dict(leaf['domain'])
    if selected and selected not in domain:
        domain[selected]=''
    base=instances(rules,domain,fac)
    extra=instances(rules,domain,fac,selected) if selected else []
    facts=list(dict.fromkeys((claim,tuple(path)) for claim,path in (extra[:width]+base[:width])))
    path=list(dict.fromkeys(v for _,trail in facts for v in trail))
    lines=['assert(('+v+'));' for v in path]+leaf['access']+['assert(('+v+'));' for v,_ in facts]
    ast=fs.node(fac['goal'])
    if selected and ast is not None and ast.type=='quantifier_expression' and ast.text.startswith(b'exists'):
        formal=next((c for c in ast.named_children if c.type=='closure_parameters'),None)
        names=sr.parameters(formal) if formal is not None else {}
        if len(names)==1:
            value=fs.replace(p.arg(ast,'body'),{next(iter(names)):selected})
            lines.append('if ('+value+') { assert(('+fac['goal']+')); }')
    return f.wrap(fac,'\n'.join(lines))


def packages(graph,plans,model):
    space=graph['space'];leaves=graph['leaves']
    for rank in range(2 if model else 1):
        chosen=[next(iter(p[rank:]),'') for p in plans]
        if model and not any(chosen):
            continue
        for width in (12,48,144):
            parts=[code(leaf,sel,width) for leaf,sel in zip(leaves,chosen)]
            size=sum(map(len,parts))
            if size<=180000:
                yield f.restore(space,'\n'.join([*parts,*graph['bridges']]))
