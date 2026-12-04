"""Compile a local induction step into finite families of observation-transport certificates."""
import re
from itertools import combinations

import recurrence_frames as rc

f,fs,p,sr=rc.f,rc.fs,rc.p,rc.sr


def beta(raw, depth=0):
    """Normalize tuple accumulators whose lambda body has sequential let bindings."""
    n=fs.node(raw)
    if n is None or depth>12 or len(raw)>1300:
        return raw
    if n.type=='call_expression':
        fn=p.unwrap(p.arg(n,'function'))
        if fn.type=='closure_expression':
            pars=sr.parameters(p.arg(fn,'parameters'))
            args=p.arg(n,'arguments').named_children
            if len(pars)==len(args):
                env=dict(zip(pars,(beta(fs.text(a),depth+1) for a in args)))
                body=p.arg(fn,'body')
                if body.type!='block':
                    return beta(fs.replace(body,env),depth+1)
                children=[v for v in body.named_children if v.type not in sr.COMMENTS]
                for item in children[:-1]:
                    d=item.named_children[-1] if item.type=='declaration_with_attrs' else item
                    pat=p.arg(d,'pattern');value=p.arg(d,'value')
                    if d.type!='let_declaration' or pat is None or value is None or not sr.IDENT.fullmatch(fs.text(pat)):
                        return raw
                    env[fs.text(pat)]=beta(fs.replace(value,env),depth+1)
                if children:
                    return beta(fs.replace(children[-1],env),depth+1)
    if n.type=='field_expression' and fs.text(p.arg(n,'field')).isdigit():
        index=int(fs.text(p.arg(n,'field')))
        base=fs.node(beta(fs.text(p.arg(n,'value')),depth+1))
        if base is not None and base.type=='tuple_expression' and index<len(base.named_children):
            return fs.text(base.named_children[index])
    return rc.norm(raw)


def quant(n):
    n=p.unwrap(n)
    if n is None or n.type!='quantifier_expression':
        return None
    params=next((c for c in n.named_children if c.type=='closure_parameters'),None)
    names=sr.parameters(params) if params else {}
    if len(names)==1:
        return next(iter(names)),p.arg(n,'body')


def ground_quant(n,variable,terms):
    return ['assert(('+fs.replace(n,{variable:t})+'));' for t in dict.fromkeys(terms)]


def seq_boundary(space,var):
    end=var+'.len() as int - 1'
    endpoint=var+'['+end+']'
    lines=['assert('+var+'.last() == '+endpoint+');','assert('+var+'.drop_last().len() + 1 == '+var+'.len());']
    for pre in space['pre']:
        n=fs.node(pre)
        q=quant(n)
        if q and fs.text(n).startswith('forall') and var in sr.words(fs.text(q[1])) and q[0] in sr.words(fs.text(q[1])):
            lines+=ground_quant(q[1],q[0],[end])
    return '\n'.join(lines)


def product_difference(post,var):
    size=var+'.len()'
    lines=[]
    for raw in post:
        root=fs.node(raw)
        if root is None:
            continue
        for n in rc.binding.scopes(root):
            pair=p.binary(n,'*')
            if not pair:
                continue
            for size_arg,other in (pair,tuple(reversed(pair))):
                if rc.binding.key(fs.text(size_arg))!=size:
                    continue
                b=fs.text(other)
                identity='('+size+' as int) * ('+b+') == (('+size+' as int) - 1) * ('+b+') + ('+b+')'
                lines.append('assert('+identity+') by (nonlinear_arith);')
    return '\n'.join(dict.fromkeys(lines))


def membership(space,var):
    prefix=var+'.drop_last()'
    parts=[]
    for fac in space['factors']:
        if len(fac['bind'])!=1:
            continue
        x=next(iter(fac['bind']))
        if not any(var+'.contains('+x+')' in rc.binding.key(z) for z in [fac['goal'],*fac['guards']]):
            continue
        i='cut_i'
        while i in space['params'] or i in fac['bind']:
            i+='_'
        def witness(s):
            return 'let '+i+' = choose |'+i+': int| 0 <= '+i+' < '+s+'.len() && '+s+'['+i+'] == '+x+';'
        step='if '+var+'.contains('+x+') {\n'+witness(var)+'\nif '+i+' < '+prefix+'.len() { assert('+prefix+'['+i+'] == '+x+'); assert('+prefix+'.contains('+x+')); } else { assert('+var+'.last() == '+x+'); }\n}\n'
        step+='if '+prefix+'.contains('+x+') {\n'+witness(prefix)+'\nassert('+var+'['+i+'] == '+x+');\n}\nif '+var+'.last() == '+x+' { assert('+var+'['+var+'.len() as int - 1] == '+x+'); }'
        parts.append(f.wrap(fac,step))
    return '\n'.join(parts)


def existential(cat,target,types,space,frame):
    pieces=[]
    for raw in frame['post']:
        n=fs.node(raw)
        if n is None or n.type!='call_expression':
            continue
        entry=rc.resolve(cat,target,types,space['params'],n)
        if not entry:
            continue
        d,_,args=entry
        values=list(rc.branch_values(p.arg(d.node,'body'),dict(zip(d.params,args))))
        for guards,v in values:
            nq=fs.node(v); q=quant(nq)
            if guards or not q or not fs.text(nq).startswith('exists'):
                continue
            vars=[k for k,ty in space['params'].items() if ty in rc.binding.NUM or ty.endswith('Id') or ty.endswith('Ptr')]
            if not vars:
                continue
            var,body=q
            terms=['0',*vars]
            for k in terms:
                prop=fs.replace(body,{var:k})
                pieces.append('if ('+prop+') { assert(('+raw+')); }')
    return '\n'.join(pieces)


def compile_frame(cat,target,graph,frame):
    space=graph['space'];types=rc.binding.TermTypes(cat,target)
    facts={}
    def add(label,step,base=''):
        if step or base:
            facts[label]=(step,base)
    for k,v in frame['change'].items():
        if space['params'][k].startswith('Seq<') and '.drop_last()' in v:
            add('Expose endpoint and instantiate its input bounds',seq_boundary(space,k))
            add('Transport a product bound across one unit of length',product_difference(frame['post'],k))
            add('Transport a membership witness between a sequence and its prefix',membership(space,k))
    ex=existential(cat,target,types,space,frame)
    add('Reuse a current key as an existential witness',ex,ex)
    conds=[]
    rhs=fs.node(frame['rhs'])
    if rhs is not None and rhs.type=='call_expression':
        entry=rc.resolve(cat,target,types,space['params'],rhs)
        if entry:
            d,_,args=entry
            vals=list(rc.branch_values(p.arg(d.node,'body'),dict(zip(d.params,args))))
            conds=[f.conjunction(gs) for gs,_ in vals if gs and len(f.conjunction(gs))<340][:1]
    if conds:
        cond=conds[0]
        add('Split on the result selector in the step equation','if '+cond+' {\n'+ex+'\n} else {\n'+ex+'\n}')
    visible=[]
    for expr in frame['post']:
        root=fs.node(expr)
        if root is None:
            continue
        for n in rc.binding.scopes(root):
            if n.type!='call_expression':continue
            entry=rc.resolve(cat,target,types,space['params'],n)
            if entry and not entry[0].library and entry[1]!=frame['path']:
                recursive=any(c.type=='decreases_clause' for c in p.rep.walk(entry[0].node))
                stmt=('reveal_with_fuel('+entry[1]+', 2);' if recursive
                      else 'reveal('+entry[1]+');')
                if stmt not in visible:visible.append(stmt)
    add('Expose the caller observation around the recursive equation','\n'.join(visible[:3]),'\n'.join(visible[:3]))
    for k,v in frame['change'].items():
        if space['params'][k].startswith('Seq<') and '.subrange(1,' in v:
            add('Identify the suffix observation with the recursive slice','assert(('+k+'.drop_first()) =~= ('+v+'));')
    return facts


def same_head_equation(post):
    for raw in post:
        root=fs.node(raw)
        if root is None:
            continue
        for n in rc.binding.scopes(root):
            pair=next((ab for op in ('==','===','=~=') if (ab:=p.binary(n,op))),None)
            if not pair:
                continue
            a,b=map(p.unwrap,pair)
            if a.type=='call_expression' and b.type=='call_expression':
                if fs.text(p.arg(a,'function'))==fs.text(p.arg(b,'function')):
                    return True
    return False


def prepare(cat,target,masked=False):
    graph=rc.prepare(cat,target,masked)
    if not graph:return None
    kept=[]
    for frame in graph['frames']:
        frame['change']={k:beta(v) for k,v in frame['change'].items()}
        frame['facts']=compile_frame(cat,target,graph,frame)
        frame['direct_first']=same_head_equation(frame['post'])
        if not frame['facts']:continue
        labels=list(frame['facts']);goal=' && '.join(frame['post'])
        question=['Select at most two relation IDs whose combination bridges this induction step.',
                  'Reply {"pick":[0,1]}.','Target '+goal[:440],
                  'Substitution '+', '.join(k+' := '+v for k,v in frame['change'].items())[:330],
                  'Branch '+frame['guard'][:200],'Equation '+frame['rhs'][:300],
                  *[str(i)+' '+v for i,v in enumerate(labels)]]
        frame['question']='\n'.join(question) if len(labels)>=2 and len('\n'.join(question))<=1650 else None
        kept.append(frame)
    if kept:
        return dict(space=graph['space'],frames=kept)


def selections(frame,reply):
    n=len(frame['facts'])
    v=reply.get('pick',[]) if isinstance(reply,dict) else []
    if not isinstance(v,list):return []
    idx=list(dict.fromkeys(i for i in v if type(i) is int and 0<=i<n))[:2]
    return ([tuple(idx)]+[(i,) for i in idx]) if idx else []


def bodies(graph,frame,ids):
    rules=list(frame['facts'].values())
    step='\n'.join(rules[i][0] for i in ids)
    base='\n'.join(rules[i][1] for i in ids)
    # The same relation may be needed in the base case, in the step, or in both.
    # Starting from the full-contract helper keeps termination and sibling obligations intact.
    skeleton=next(rc.candidates(graph,frame))
    split=skeleton.rfind('\nif '+frame['guard']+' {')
    if split<0:return
    pre,rest=skeleton[:split],skeleton[split:]
    close=rest.rfind('\n}\n}')
    if close<0:return
    left=rest[:close]
    fuel='reveal_with_fuel('+frame['path']+', 3);'
    direct=f.restore(graph['space'],fuel+'\n'+base+'\nif '+frame['guard']+' {\n'+step+'\n}')
    if frame['direct_first']:
        yield direct
    for reveal in (fuel,''):
        yield pre+'\n'+reveal+left+'\n'+step+'\n} else {\n'+base+'\n}\n}'
    if not frame['direct_first']:
        yield direct


def all_ids(frame):
    n=len(frame['facts'])
    yield tuple(range(n))
    yield from combinations(range(n),2)
    yield from ((i,) for i in range(n))
