"""Lift public pointwise predicates into eigenvariable scopes shared with the caller's demands."""
from collections import defaultdict
from functools import lru_cache
from itertools import islice

import local_context_search as context

f,fs,p,sr,w=context.f,context.fs,context.p,context.sr,context.w
search=context.search


class Interfaces(context.Interfaces):
    @lru_cache(maxsize=4096)
    def patterns_in_scope(self,d):
        patterns=set(super().patterns_in_scope(d))
        for n in search.ground.clauses(d,'requires'):
            patterns.update(t for t,_ in context.observations(self,d,n,d.params))
        return sorted(patterns,key=lambda t:(-w.weight(t),t))


def trigger(fac):
    if not fac['bind']:
        return ''
    covers=f.triggers.trigger_covers(dict(bind=fac['bind'],body=f.conjunction(fac['guards'])+' ==> ('+fac['goal']+')'),
                                     whole_calls=True)
    return '#![trigger '+', '.join(covers[0])+'] ' if covers else ''


def definition(engine,d,node,types):
    if node.type!='call_expression':
        return None
    fun=p.arg(node,'function')
    name,args=p.call(node)
    if fun.type=='field_expression':
        receiver=p.arg(fun,'value')
        ty=types.get(fs.text(receiver)) or engine.ty(engine.normalize(w.term(receiver),d),d)
        name=fs.text(p.arg(fun,'field'))
        possible=[decl for decl in engine.cat.byname[name] if not decl.library and decl.mode=='spec'
                  and 'self' in decl.params and (not ty or decl.owner==(d.owner if ty=='Self' else ty))]
        if len(possible)!=1:
            return None
        decl=possible[0]
        args=[receiver,*args]
    else:
        decl=engine.lookup(d,name)
    if not decl or len(decl.params)!=len(args):
        return None
    body=p.arg(decl.node,'body')
    if body is None or len(body.text)>1700:
        return None
    if decl.module!=d.module and (not decl.public or b'open' not in decl.node.text[:body.start_byte-decl.node.start_byte]):
        return None
    roots=[c for c in body.named_children if c.type not in sr.COMMENTS]
    if len(roots)!=1:
        return None
    actual=dict(zip(decl.params,(fs.text(a) for a in args)))
    try:
        return fs.replace(roots[0],actual),roots[0]
    except ValueError:
        return None


def universal_sources(engine,d,fac):
    roots=[fs.text(n) for n in search.ground.clauses(d,'requires')]+fac['guards']
    seen=set()
    def discover(text,depth):
        if text in seen:
            return
        seen.add(text)
        for n in context.parts(text):
            q=context.quantified(n,b'forall')
            if q and len(q[0])==1:
                yield q
            elif depth<2:
                unfolded=definition(engine,d,n,{**d.params,**fac['bind']})
                if unfolded:
                    yield from discover(unfolded[0],depth+1)
    return list(islice((q for s in roots for q in discover(s,0)),4))


def element_groups(engine,d,base,fac):
    goal=fs.node(fac['goal'])
    equality=p.binary(goal,'==') if goal is not None else None
    if not equality:
        return []
    sources=universal_sources(engine,d,fac)
    if not sources:
        return []
    fresh=fs.Focus(engine.cat,d)
    fresh.used.update(set(fac['bind'])|sr.words(fac['goal']+' '+' '.join(fac['guards'])))
    idx=fresh.fresh()
    left,right=map(fs.text,equality)
    # Lift indices only when the visible predicate actually indexes a value at its binder.
    contexts=defaultdict(list)
    for names,body in sources:
        k,ty=next(iter(names.items()))
        if ty not in ('','int','nat','usize'):
            continue
        text=sr.render(body,{k:idx})
        inner=fs.node(f.clean(text))
        imp=p.binary(inner,'==>') if inner is not None else None
        if not imp:
            continue
        guard,point=map(fs.text,imp)
        if not any(n.type=='index_expression' and idx in sr.words(fs.text(n)) for n in p.rep.walk(imp[1])):
            continue
        contexts[ty or 'int'].append((guard,point))
    result=[]
    for ty,items in contexts.items():
        guards=list(dict.fromkeys(g for g,_ in items))
        point_goal='('+left+')['+idx+'] == ('+right+')['+idx+']'
        bound={**fac['bind'],idx:ty}
        pointwise=dict(goal=point_goal,bind=bound,guards=[*fac['guards'],*guards,*(s for _,s in items)])
        groups=context.local_groups(engine,d,base,pointwise)
        if not groups:
            continue
        emitted_fac=dict(goal=point_goal,bind={idx:ty},guards=guards,trigger='')
        # Explicit field extensionality is applicable when the producer is a visible record constructor.
        fields=set()
        for n in equality:
            definition_body=definition(engine,d,n,{**d.params,**fac['bind']})
            if definition_body and definition_body[1].type=='struct_expression':
                tree=p.arg(definition_body[1],'body')
                if tree:
                    fields.update(fs.text(key) for c in tree.named_children if (key:=p.arg(c,'field')) is not None)
        ext=['assert(('+left+').'+key+' =~= ('+right+').'+key+');' for key in sorted(fields)]
        ext.append('assert(('+left+') =~= ('+right+'));')
        if hasattr(engine,'indexed_field') and len(fields)==1:
            field=next(iter(fields))
            if engine.indexed_field(d,equality,field,fac['bind']):
                emitted_fac['goal']='('+left+').'+field+'['+idx+'] == ('+right+').'+field+'['+idx+']'
        for label,batch in groups:
            # Each universal is a proof, including its own antecedent and independently checked point facts.
            body='\n'.join(dict.fromkeys(
                [*('if '+g+' { assert('+s+'); }' for g,s in items),
                 *(s.call for s in batch if s.call),*('assert('+s.fact+');' for s in batch if s.fact)]))
            local='\n'.join(dict.fromkeys('if '+g+' { assert('+s+'); }' for g,s in items))
            with_calls=f.wrap(emitted_fac,body)+'\n'+'\n'.join(ext)
            without=f.wrap(emitted_fac,local)+'\n'+'\n'.join(ext)
            result.append(('pointwise '+label,[context.Step(with_calls,'',max(s.score for s in batch))],without))
    return result


def prepare(engine,d):
    if d is None or d.mode!='proof' or d.result or p.arg(d.node,'body') is None:
        return None
    space=f.build(engine.cat,d)
    if not space:
        return None
    base=context.previous.projection.Local(engine,d)
    sites=[]
    stripped={}
    for fac in context.scope_sites(engine.cat,d,trigger):
        if hasattr(engine,'bound_types'):
            fac=dict(fac,bind=engine.bound_types(d,fac))
        direct=context.local_groups(engine,d,base,fac)
        lifted=element_groups(engine,d,base,fac)
        groups=[(label,batch) for label,batch,_ in lifted[:4]]+direct
        if groups:
            sites.append((fac,groups[:8]))
            stripped.update((batch[0].call,short) for _,batch,short in lifted)
    if not sites:
        return None
    pivot=max(range(len(sites)),key=lambda i:len(sites[i][1]))
    fac,groups=sites[pivot]
    q=search.local_question(' '.join([*fac['guards'][-1:],fac['goal']]),[s for s,_ in groups])
    if q:
        q=q.replace('facts to carry into the next lemma call','observations to instantiate in this local obligation')
    return dict(space=space,sites=sites,pivot=pivot,groups=groups,question=q,stripped=stripped)


def programs(graph,selected=()):
    # Restore the same pointwise skeleton in the no-project-call control.
    for program in context.programs(graph,selected):
        if graph['stripped']:
            short=program['body']
            for call in program['calls']:
                short=short.replace(call,graph['stripped'].get(call,''))
            program['consumer']=short
        yield program
