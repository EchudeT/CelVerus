"""Compile a scoped sequent to bounded premise instances, witness moves, and nested Verus assertions."""
from itertools import islice, product
import re

import focused_specs as fs
import scoped_relations as sr
import substitution_space as joins
from local_cut_search import expr
from observer_helpers import conjunction
from system_contracts import clauses

p=fs.p
MAX_LEAVES=10


def records(h,bind,guards,trail):
    """The trail remembers the abstract observations needed to trigger their ground instances."""
    typ=h['kind']
    here=trail+[(guards,h['expr'])]
    if typ=='forall':
        yield from records(h['child'],{**bind,**h['bind']},guards,here)
    elif typ=='and':
        for c in h['children']:
            yield from records(c,bind,guards,here)
    elif typ=='implies':
        yield from records(h['child'],bind,guards+[h['guard']],here)
    else:
        yield dict(bind=bind,guards=guards,trail=here,goal=h['expr'],kind=typ,
                   witness=h.get('bind',{}),body=h.get('body',''))


def observations(n):
    if n is None:
        return []
    accepted={'identifier','field_expression','index_expression','call_expression','integer_literal','binary_expression'}
    return [(joins.tree(c,set()),fs.text(c)) for c in p.rep.walk(n) if c.type in accepted and len(c.text)<300]


def grounding(rule,goal,local,types):
    form=fs.node(rule['goal'])
    if form is None:
        return []
    names=rule['bind']
    patterns=[joins.tree(c,set(names)) for c in p.rep.walk(form) if c.type in ('call_expression','index_expression','field_expression','binary_expression')]
    terms=[]
    for val in [goal,*local[:5]]:
        terms.extend(observations(fs.node(val)))
    bytext=dict(terms)
    seeds=[({},0)]
    for pat in patterns[:16]:
        for value,_ in terms:
            if value[0]!=pat[0]:
                continue
            m=joins.align(pat,value,{})
            if m is not None and all(z in bytext for z in m.values()):
                seeds.append(({k:bytext[z] for k,z in m.items()},4+len(m)+(3 if pat==patterns[0] else 0)))
    results={}
    for seed,weight in sorted(seeds,key=lambda x:-x[1])[:12]:
        slots=[]
        for k,ty in names.items():
            vals=[v for v,t in types.items() if sr.comparable(t,ty)]
            if ty in ('nat','int','usize'):
                vals.extend(['0','1'])
            slots.append([seed[k]] if k in seed else vals[:5])
        for values in islice(product(*slots),32):
            assignment=dict(zip(names,values))
            output=sr.substitute(rule['goal'],assignment)
            score=weight+len(set(sr.IDENT.findall(output)) & set(sr.IDENT.findall(goal)))
            score+=sum(k in goal for k in values)+len(set(values))*.2
            if joins.tree(form,set(names)) in patterns and output==goal:
                score+=8
            results[values]=max(score,results.get(values,0))
    return sorted(((rank,dict(zip(names,k))) for k,rank in results.items()),key=lambda z:(-z[0],tuple(z[1].values())))[:6]


def evidence(rule,env):
    env={k:'('+v+')' for k,v in env.items()}
    lines=[]
    for guards,term in rule['trail']:
        if len(term)>1100:
            continue
        fact=sr.substitute(term,env)
        # Already-assumed explicit quantifiers need no standalone reassertion.
        if fact.lstrip().startswith(('forall','exists')):
            continue
        stmt='assert(('+fact+'));'
        if guards:
            stmt='if '+sr.substitute(conjunction(guards),env)+' { '+stmt+' }'
        lines.append(stmt)
    return list(dict.fromkeys(lines))


def field_types(t,kind):
    root=t.node
    while root.parent is not None:
        root=root.parent
    m=re.fullmatch(r'(\w+)(?:<(.+)>)?',kind.strip())
    if not m:
        return []
    def structs(n):
        if n.type=='struct_item':
            yield n
        elif n.type!='function_item':
            for c in n.named_children:
                yield from structs(c)
    decls=[d for d in structs(root) if fs.text(p.arg(d,'name'))==m[1]]
    if len(decls)!=1:
        return []
    d=decls[0]
    formal=p.arg(d,'type_parameters')
    keys=[] if formal is None else re.findall(r'\b[A-Z]\w*\b',fs.text(formal))
    args=[a.strip() for a in (m[2] or '').split(',')]
    subst=dict(zip(keys,args))
    body=p.arg(d,'body')
    if body is None:
        return []
    fields=[]
    for c in body.named_children:
        name,ty=p.arg(c,'name'),p.arg(c,'type')
        if name is not None and ty is not None:
            fields.append((fs.text(name),sr.substitute(fs.text(ty),subst)))
    return fields if 1<=len(fields)<=3 else []


def equality(a,b,ty,focus,depth=0):
    goal='('+a+') == ('+b+')'
    base=dict(kind='atom',expr=goal)
    if depth>3:
        return base
    fn=re.fullmatch(r'spec_fn\s*\(([^()]*)\)\s*->\s*(.+)',ty)
    if fn:
        types=[v.strip() for v in fn[1].split(',') if v.strip()]
        if not 1<=len(types)<=2:
            return base
        bind={focus.fresh():v for v in types}
        args=', '.join(bind)
        child=equality('('+a+')('+args+')','('+b+')('+args+')',fn[2],focus,depth+1)
        return dict(kind='ext',expr=goal,left=a,right=b,child=dict(kind='forall',bind=bind,
                    body=child['expr'],expr=goal,child=child))
    if ty.startswith(('Seq<','Set<','Map<')):
        return dict(kind='ext',expr=goal,left=a,right=b,child=base)
    fields=field_types(focus.target,ty)
    if fields and any('spec_fn' in v for _,v in fields):
        return dict(kind='and',expr=goal,children=[equality('('+a+').'+k,'('+b+').'+k,v,focus,depth+1) for k,v in fields])
    return base


def build(cat,t):
    if not t or t.mode!='proof' or t.result:
        return None
    original=p.arg(t.node,'body')
    pre=[fs.text(n) for n in clauses(t,'requires')]
    post=[fs.text(n) for n in clauses(t,'ensures')]
    focus=fs.Focus(cat,t)
    focus.used.update(sr.words(' '.join(pre+post)))
    schemas=[]
    for h in pre:
        schemas.extend(records(focus.shape(h),{},[],[]))
    roots=[]
    for prop in post[:7]:
        shape=focus.shape(prop)
        n=fs.node(prop)
        sides=p.binary(n,'==') if n is not None else None
        if shape['kind']=='atom' and sides:
            a,b=map(fs.text,sides)
            ty=t.params.get(a) or t.params.get(b)
            if ty:
                shape=equality(a,b,ty,focus)
        roots.append(shape)
    if not any(h['kind']!='atom' for h in roots):
        return None
    leaves=[]
    def visit(h,bindings,guards):
        typ=h['kind']
        if typ in ('forall','ext'):
            visit(h['child'],{**bindings,**h.get('bind',{})},guards)
        elif typ=='and':
            for c in h['children']:
                visit(c,bindings,guards)
        elif typ=='implies':
            visit(h['child'],bindings,[*guards,h['guard']])
        elif len(leaves)<MAX_LEAVES:
            leaf=dict(goal=h['expr'],bind=bindings,guards=guards,kind=typ,witness=h.get('bind',{}),
                      body=h.get('body',''),rules=[],instances=[],witnesses=[])
            h['id']=len(leaves)
            leaves.append(leaf)
    for h in roots:
        visit(h,{},[])
    if not leaves:
        return None
    for leaf in leaves:
        types={**t.params,**leaf['bind']}
        schemas_here=list(schemas)
        for guard in leaf['guards'][:4]:
            schemas_here.extend(records(focus.shape(guard),{},[],[]))
        ranked=[]
        for rule in schemas_here[:45]:
            for rank,env in grounding(rule,leaf['goal'],leaf['guards'],types):
                if rule['kind']=='exists' and len(rule['witness'])==1:
                    var,ty=next(iter(rule['witness'].items()))
                    val=sr.substitute(rule['body'],env)
                    if ty:
                        leaf['witnesses'].append(dict(ty=ty,term='(choose |'+var+': '+ty+'| '+val+')'))
                ranked.append((rank,rule,env))
        ranked.sort(key=lambda z:(-z[0],len(z[1]['goal']),tuple(z[2].values())))
        menus=[]
        for rank,rule,env in sorted(ranked,key=lambda z:(not bool(z[1]['bind']),-z[0])):
            if rule not in menus:
                menus.append(rule)
            if len(menus)==4:
                break
        leaf['rules']=menus
        facts=[]
        for _,rule,env in ranked[:14]:
            lines=evidence(rule,env)
            if lines and lines not in facts:
                facts.append(lines)
        leaf['instances']=facts[:6]
        leaf['witnesses']=list({v['term']:v for v in leaf['witnesses']}.values())[:4]
    priority=lambda i:(bool(leaves[i]['witness']),len(leaves[i]['bind'])+min(2,len(leaves[i]['guards'])),
                       bool(leaves[i]['rules']),-len(leaves[i]['goal']))
    focus_id=max(range(len(leaves)),key=priority)
    leaf=leaves[focus_id]
    scope=dict(goal=leaf['goal'],guard=conjunction(leaf['guards']) if leaf['guards'] else '',bind=leaf['bind'])
    calls=joins.actual_rules(cat,t,scope,clauses(t,'requires'),clauses(t,'ensures'))[:4]
    return dict(roots=roots,leaves=leaves,focus=focus_id,params=t.params,pre=pre,calls=calls,
                base=p.txt(original),region=[original.start_byte,original.end_byte])


def question(s):
    leaf=s['leaves'][s['focus']]
    if len(leaf['goal'])>620:
        return None
    lines=['Fill ONE inner proof step. Enumerate up to two alternatives. I=[premise ID, terms for its binders]; '
           'C=optional call ID; B=optional local Boolean fact; W=optional existential witness term. '
           'Return JSON {"plans":[{"I":[0,["term"]],"B":"","W":"","C":null}]}; omit unused fields.',
           'Scope '+', '.join(k+':'+v for k,v in {**s['params'],**leaf['bind']}.items()),'Goal '+leaf['goal']]
    for g in leaf['guards'][-3:]:
        if len(g)<280:
            lines.append('Here '+g)
    for g in s['pre'][:3]:
        if len(g)<220 and g not in leaf['guards']:
            lines.append('Given '+g)
    for i,r in enumerate(leaf['rules']):
        fact=(conjunction(r['guards'])+' ==> ' if r['guards'] else '')+r['goal']
        if len(fact)<370:
            lines.append('P'+str(i)+'('+', '.join(k+':'+v for k,v in r['bind'].items())+'): '+fact)
    for i,c in enumerate(s['calls']):
        if len(c['call'])+len(c['fact'])<240:
            lines.append('C'+str(i)+' '+c['call']+' gives '+c['fact'])
    return '\n'.join(lines) if sum(map(len,lines))+len(lines)<=2100 else None


def decode(s,reply):
    if not isinstance(reply,dict) or not isinstance(reply.get('plans'),list):
        return []
    leaf=s['leaves'][s['focus']]
    result=[]
    for v in reply['plans'][:2]:
        if not isinstance(v,dict):
            continue
        lines=[]
        inst=v.get('I')
        if isinstance(inst,list) and len(inst)==2:
            j=joins.number(inst[0],'P',len(leaf['rules']))
            if j is not None and isinstance(inst[1],list):
                binds=leaf['rules'][j]['bind']
                if len(binds)==len(inst[1]) and all(expr(x) for x in inst[1]):
                    lines+=evidence(leaf['rules'][j],dict(zip(binds,inst[1])))
        c=joins.number(v.get('C'),'C',len(s['calls']))
        if c is not None:
            call=s['calls'][c]
            lines.append('if '+call['guard']+' { '+call['call']+' }' if call['guard'] else call['call'])
        fact=expr(v.get('B'))
        if fact:
            lines.append('assert(('+fact+'));')
        witness=expr(v.get('W')) if leaf['kind']=='exists' else None
        if lines or witness:
            result.append(dict(lines=lines,witness=witness))
    return result


def packages(s,plans=None,*,quantifier=None,variants=None):
    def compile_node(h,width,plan,restate,use_calls):
        kind=h['kind']
        if kind=='and':
            proof='\n'.join(compile_node(c,width,plan,restate,use_calls) for c in h['children'])
        elif kind=='ext':
            proof=compile_node(h['child'],width,plan,restate,use_calls)+'\nassert(('+h['left']+') =~= ('+h['right']+'));'
        elif kind=='implies':
            proof='if ('+h['guard']+') {\n'+compile_node(h['child'],width,plan,restate,use_calls)+'\n}'
        elif kind=='forall':
            inner=h['child']
            # The original quantified formula may carry a trigger on the pre-implication expression.
            # Preserve its body and let the inner proof introduce the local guard.
            detail=compile_node(inner,width,plan,restate,use_calls)
            proof=(quantifier(h,detail) if quantifier else sr.introduced(sr.Quant(h['bind'],'',h['body'],()),detail))
        else:
            if 'id' not in h:
                return ''
            leaf=s['leaves'][h['id']]
            lines=[line for batch in leaf['instances'][:width] for line in batch]
            selected=h['id']==s['focus']
            if use_calls and selected:
                for call in s['calls'][:2]:
                    lines.append('if '+call['guard']+' { '+call['call']+' }' if call['guard'] else call['call'])
            if plan and selected:
                lines+=plan['lines']
            if kind=='exists' and len(leaf['witness'])==1:
                var,ty=next(iter(leaf['witness'].items()))
                terms=([plan['witness']] if selected and plan and plan.get('witness') else [])
                terms+=[a['term'] for a in leaf['witnesses'] if a['ty']==ty]
                terms+=[x for x,v in {**s['params'],**leaf['bind']}.items() if v==ty]
                if terms:
                    lines.append('assert(('+sr.substitute(leaf['body'],{var:'('+terms[0]+')'})+'));')
            return '\n'.join(dict.fromkeys(lines))
        # A synthetic extensional child contains fresh variables that are not bound at its parent.
        if restate and kind in ('implies','and','exists') and len(h['expr'])<650:
            proof+='\nassert(('+h['expr']+'));'
        return proof

    alternatives=plans if plans is not None else [None]
    for plan in alternatives:
        for width,restate,calls in (variants or [(0,False,False),(2,False,False),(6,False,False),(3,True,False),(4,False,True)]):
            parts=[compile_node(h,width,plan,restate,calls) for h in s['roots']]
            body='{\n'+'\n'.join(parts)+'\n'+s['base'][1:]
            if len(body)<=48000:
                yield body
