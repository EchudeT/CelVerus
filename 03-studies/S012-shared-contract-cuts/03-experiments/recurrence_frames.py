"""Lift the transitions of visible recursive specifications to induction on the caller's whole contract."""
import re

import binding_closure as binding
import induction_space
import observer_laws as laws
from local_cut_search import expr

t, f, fs, p, sr=binding.t,binding.f,binding.fs,binding.p,binding.sr


def norm(raw,depth=0):
    """Reduce tuple projections and beta-redexes from higher-order folds, keeping other operators intact."""
    n=fs.node(raw)
    if n is None or depth>8 or len(raw)>1350:
        return raw
    if n.type=='call_expression':
        fn=p.unwrap(p.arg(n,'function'))
        if fn.type=='closure_expression':
            pars=sr.parameters(p.arg(fn,'parameters'))
            args=p.arg(n,'arguments').named_children
            if len(pars)==len(args):
                body=p.arg(fn,'body')
                sub=dict(zip(pars,map(fs.text,args)))
                try:
                    return block_value(body,sub,depth+1)
                except ValueError:
                    return raw
    if n.type=='field_expression':
        k=fs.text(p.arg(n,'field'))
        if k.isdigit():
            base=fs.node(norm(fs.text(p.arg(n,'value')),depth+1))
            if base is not None and base.type=='tuple_expression' and int(k)<len(base.named_children):
                return norm(fs.text(base.named_children[int(k)]),depth+1)
    if n.type=='parenthesized_expression':
        return norm(fs.text(n.named_children[0]),depth+1)
    # Reduce beta or tuple projection at descendant positions only, not across another binder.
    edits=[]
    for child in n.named_children:
        if child.type in sr.BINDERS or child.type in ('identifier','type_identifier','field_identifier','integer_literal','self'):
            continue
        old=fs.text(child)
        if '.0' not in old and '.1' not in old and '|' not in old:
            continue
        new=norm(old,depth+1)
        if new!=old:
            edits.append((child.start_byte-n.start_byte,child.end_byte-n.start_byte,('('+new+')').encode()))
    val=n.text
    for lo,hi,new in reversed(edits):
        val=val[:lo]+new+val[hi:]
    return fs.text(n) if not edits else val.decode()


def block_value(node,env,depth=0):
    if node.type!='block':
        return norm(fs.replace(node,env),depth+1)
    local=dict(env)
    children=[x for x in node.named_children if x.type not in sr.COMMENTS]
    for decl in children[:-1]:
        if decl.type!='let_declaration':
            raise ValueError('non-expression block')
        pat=p.arg(decl,'pattern'); v=p.arg(decl,'value')
        if v is None or pat is None or not sr.IDENT.fullmatch(fs.text(pat)):
            raise ValueError('pattern binding')
        local[fs.text(pat)]=norm(fs.replace(v,local),depth+1)
    if not children:
        raise ValueError('empty block')
    return norm(fs.replace(children[-1],local),depth+1)


def branch_values(n,env,guards=(),depth=0):
    if depth>8:
        return
    if n.type in ('parenthesized_expression','expression_statement') and len(n.named_children)==1:
        yield from branch_values(n.named_children[0],env,guards,depth+1)
    elif n.type=='block':
        local=dict(env)
        children=[c for c in n.named_children if c.type not in sr.COMMENTS]
        for child in children[:-1]:
            pat=p.arg(child,'pattern'); val=p.arg(child,'value')
            if child.type!='let_declaration' or val is None or not sr.IDENT.fullmatch(fs.text(pat)):
                return
            local[fs.text(pat)]=norm(fs.replace(val,local))
        if children:
            yield from branch_values(children[-1],local,guards,depth+1)
    elif n.type=='if_expression':
        cond=fs.replace(p.arg(n,'condition'),env)
        yes=p.arg(n,'consequence');no=p.arg(n,'alternative')
        yield from branch_values(yes,env,(*guards,cond),depth+1)
        if no is not None and no.named_children:
            yield from branch_values(no.named_children[-1],env,(*guards,'!('+cond+')'),depth+1)
    else:
        yield list(guards),norm(fs.replace(n,env))


def resolve(cat,target,types,env,n):
    callee=p.arg(n,'function')
    if callee is None:
        return None
    method=callee.type=='field_expression'
    name=fs.text(p.arg(callee,'field') if method else callee).split('::<')[0].split('::')[-1]
    args=[fs.text(c) for c in p.arg(n,'arguments').named_children if c.type not in sr.COMMENTS]
    if method:
        args.insert(0,fs.text(p.arg(callee,'value')))
    candidates=[]
    owner=types.infer(args[0],env).lstrip('&').strip().split('<')[0] if method else ''
    for d in cat.byname.get(name,()):
        if d.mode!='spec' or len(d.params)!=len(args) or ('self' in d.params)!=method:
            continue
        body=p.arg(d.node,'body')
        if body is None or (len(body.text)>2800):
            continue
        if (d.library or d.module!=target.module) and (not d.public or b'open' not in d.node.text[:body.start_byte-d.node.start_byte]):
            continue
        if method and owner and owner!=d.owner.split('<')[0]:
            continue
        path=laws.std_path(cat,d) if d.library else induction_space.reveal_path(cat,d,target)
        if not path:
            continue
        candidates.append((int(not d.library)+int(d.owner==target.owner and d.module==target.module),d,path))
    if not candidates:
        return None
    score=max(v[0] for v in candidates)
    best=[v for v in candidates if v[0]==score]
    return (best[0][1],best[0][2],args) if len(best)==1 else None


def unpack(old,new,env,changes):
    """A compound accumulator may bind more than one theorem argument."""
    a=fs.node(old); b=fs.node(new)
    if a is None or b is None:
        return False
    x,y=fs.text(a),fs.text(b)
    if a.type=='type_cast_expression':
        v=fs.text(p.arg(a,'value'))
        if v in env and fs.text(p.arg(a,'type'))==env[v]:
            x=v
    if binding.key(x)==binding.key(y):
        return True
    if x in env and x!='self':
        if x in changes and changes[x]!=y:
            return False
        changes[x]=y
        return True
    if a.type=='tuple_expression':
        targets=b.named_children if b.type=='tuple_expression' else []
        return all(unpack(fs.text(v),fs.text(targets[i]) if len(targets)==len(a.named_children) else
                          norm('('+y+').'+str(i)),env,changes) for i,v in enumerate(a.named_children))
    return False


def measures(d,env):
    ds=next((c for c in p.rep.walk(d.node) if c.type=='decreases_clause'),None)
    if ds is None:
        return []
    result=[]
    for n in ds.children:
        if n.type in ('when','via','when_clause','via_clause'):
            break
        if not n.is_named or n.type in sr.COMMENTS:
            continue
        value=norm(fs.replace(n,env))
        if len(value)<=230:
            result.append(value)
    return result[:4]


def discover(cat,target,types,space):
    candidates=[]
    forms=[*f.clauses(target,'ensures'),*f.clauses(target,'requires')]
    queue=[(fs.text(n),0) for field in forms for n in p.rep.walk(field) if n.type=='call_expression']
    seen=set()
    for raw,depth in queue:
        if raw in seen or len(seen)>=65 or len(raw)>1300:
            continue
        seen.add(raw);use=fs.node(raw)
        if use is None or use.type!='call_expression':
            continue
        resolved=resolve(cat,target,types,space['params'],use)
        if not resolved:
            continue
        d,path,actual=resolved
        env=dict(zip(d.params,actual))
        try:
            branches=list(branch_values(p.arg(d.node,'body'),env))
            ranks=measures(d,env)
        except (ValueError,RecursionError):
            continue
        for guards,value in branches:
            n=fs.node(value)
            if n is None:
                continue
            for rec in binding.scopes(n):
                if rec.type!='call_expression':
                    continue
                nxt=resolve(cat,target,types,space['params'],rec)
                if not nxt:
                    continue
                if nxt[0] is not d:
                    if depth<2 and len(queue)<180:
                        queue.append((fs.text(rec),depth+1))
                    continue
                if not ranks or any(len(v)>420 for v in nxt[2]):
                    continue
                changes={}
                if not all(unpack(a,b,space['params'],changes) for a,b in zip(actual,nxt[2])) or not changes:
                    continue
                if not any(sr.words(m)&changes.keys() for m in ranks):
                    continue
                # Discard unchanged prefixes and constants from a lexicographic rank.
                changing=[m for m in ranks if sr.words(m)&changes.keys()]
                if not changing:
                    continue
                candidates.append(dict(call=raw,path=path,guard=f.conjunction(guards) if guards else 'true',
                                       change=changes,rank=', '.join(changing),branches=branches,depth=depth))
    unique={}
    for c in candidates:
        unique.setdefault((tuple(sorted(c['change'].items())),c['rank'],c['guard']),c)
    return sorted(unique.values(),key=lambda c:(c['depth'],-len(c['change']),len(c['guard']),c['call']))[:4]


def prepare(cat,target,masked=False):
    if target is None or target.mode!='proof' or target.result:
        return None
    space=f.build(cat,target,masked=masked)
    if not space or space['where']:
        return None
    types=binding.TermTypes(cat,target)
    frames=discover(cat,target,types,space)
    if not frames:
        return None
    post=[fs.text(n) for n in f.clauses(target,'ensures')]
    for frame in frames:
        changes=frame['change']
        frame['next_pre']=[fs.replace(n,changes) for n in f.clauses(target,'requires') if sr.words(fs.text(n))&changes.keys()]
        frame['post']=post
        names=set(space['params']);goal=next((q for q in post if sr.words(q)&changes.keys()),post[0])
        avail=[]
        for v in (space['factors'][0]['calls'] if space['factors'] else []):
            # Pre-bind a visible call. Present only an executable ID to the model.
            actual=[]
            for name,ty in v['params'].items():
                opts=[k for k,typ in space['params'].items() if typ==ty and k!='self']
                if name=='self' and 'self' in names:opts=['self']
                if not opts:
                    break
                actual.append(name if name in opts else opts[0])
            else:
                if 'self' in v['params']:
                    call='('+actual[0]+').'+v['name']+'('+', '.join(actual[1:])+');'
                else:
                    call=v['path']+'('+', '.join(actual)+');'
                if call not in avail:
                    avail.append(call)
        frame['options']=avail[:4]
        frame['rhs']=next((val for gs,val in frame['branches'] if (f.conjunction(gs) if gs else 'true')==frame['guard']),'')
        q=['One induction step. Give up to two local Boolean facts or listed call IDs that connect the IH to the goal.',
           'Reply {"facts":["expr"],"calls":[0]}. No proof code.','Goal '+goal,
           'Step if '+frame['guard'],'IH = same contract after '+', '.join(k+' := '+v for k,v in changes.items()),
           'Variables '+', '.join(k+':'+v for k,v in space['params'].items())]
        equation=frame['call']+' = '+frame['rhs']
        if len(equation)<=560:
            q.append('Step equation '+equation)
        if frame['next_pre']:
            q.append('Needed for IH '+frame['next_pre'][0])
        defs=[d for fac in space['factors'] for d in fac['defs'] if d.split('(')[0] in sr.words(frame['rhs'])
              and d.split('(')[0]!=frame['path'].split('::')[-1]]
        if defs and len('\n'.join(q))+len(defs[0])<1430:
            q.append('Available definition '+defs[0])
        for i,call in enumerate(frame['options']):
            if len('\n'.join(q))+len(call)<1640:
                q.append('C'+str(i)+' '+call)
        frame['question']='\n'.join(q) if len('\n'.join(q))<=1650 else None
    return dict(space=space,frames=frames)


def extra_facts(frame,plans):
    if not isinstance(plans,dict):
        return []
    vals=plans.get('facts',[])
    facts=['assert(('+x+'));' for v in vals[:2] if (x:=expr(v))] if isinstance(vals,list) else []
    ids=plans.get('calls',[])
    calls=[frame['options'][i] for i in ids[:2] if type(i) is int and 0<=i<len(frame['options'])] if isinstance(ids,list) else []
    ops=list(dict.fromkeys(calls+facts))
    return list(dict.fromkeys([*ops,'\n'.join(ops)])) if ops else []


def candidates(graph,frame,extra=''):
    space=graph['space']
    args=[k for k in space['params'] if k!='self']
    receiver='self.' if space['method'] else 'Self::' if space['associated'] else ''
    next_args=', '.join(frame['change'].get(k,k) for k in args)
    pre=space['pre'];post=frame['post']
    req='requires '+', '.join(pre)+',\n' if pre else ''
    # The helper carries the full postcondition, so sibling conjuncts and quantified observations
    # are available at the recursive instance exactly as they are in the original contract.
    name='fact_induct_'+t.kernel.digest(frame['call']+frame['guard']+str(frame['change'])+str(post))[:16]
    sig='proof fn '+name+space['generic']+space['signature']+'\n'+req+'ensures '+', '.join(post)+',\ndecreases '+frame['rank']+',\n'
    body_call=receiver+name+'('+', '.join(args)+');'
    recurse=receiver+name+'('+next_args+');'
    guard=frame['guard'];needed=frame['next_pre']
    preproof='\n'.join('assert(('+g+'));' for g in needed)
    one=frame['rhs']
    eq='assert(('+frame['call']+') == ('+one+'));' if one else ''
    fuel='reveal_with_fuel('+frame['path']+', 3);'
    guard_ih='if '+f.conjunction(needed)+' { '+recurse+' }' if needed else recurse
    observations=[]
    for var,val in frame['change'].items():
        if space['params'][var].startswith('Seq<') and '.drop_last()' in val:
            observations.append('assert('+var+' =~= ('+val+').push('+var+'.last()));')
    support='\n'.join(observations)
    lift='\n'.join(f.wrap(fac,'') for fac in space['factors'][:8])
    if extra:
        variants=[(fuel,recurse+'\n'+extra),(fuel,extra+'\n'+recurse),
                  ('',recurse+'\n'+extra),(fuel,recurse+'\n'+support+'\n'+extra+'\n'+lift)]
    else:
        variants=[('',recurse),(fuel,recurse),(fuel,recurse+'\n'+support+'\n'+lift),
                  (fuel,preproof+'\n'+recurse+'\n'+eq),(fuel,guard_ih)]
    for reveal,block in variants:
        helper=sig+'{\n'+reveal+'\nif '+guard+' {\n'+block+'\n}\n}'
        yield f.restore(space,body_call,helper)
    yield f.restore(space,fuel+'\nif '+guard+' {\n'+eq+'\n'+extra+'\n}')
