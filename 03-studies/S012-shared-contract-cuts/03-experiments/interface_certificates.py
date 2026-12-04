"""Compile observations in public interfaces to typed solver queries or witness-producing continuations."""
import re
from itertools import islice, product

import recurrence_frames as rf
import binding_closure as b

p,fs,f,sr=rf.p,rf.fs,rf.f,rf.sr


def assign(plan,label,body):
    if body and body not in plan.values():
        key=label
        i=1
        while key in plan:
            i+=1
            key=label+' #'+str(i)
        plan[key]=body


def quant(n):
    if n is None or n.type!='quantifier_expression':return None
    pars=next((c for c in n.named_children if c.type=='closure_parameters'),None)
    return (sr.parameters(pars),p.arg(n,'body')) if pars is not None else None


def subst(raw,env):
    return sr.substitute(raw,{k:'('+v+')' for k,v in env.items()})


def assert_expr(x):
    return 'assert(('+x+'));'


def opaque(cat,d,space,out):
    forms=' '.join([*space['pre'],*(fs.text(n) for n in f.clauses(d,'ensures'))])
    visible=[]
    for dec in cat.decls:
        if dec.library or dec.mode!='spec' or dec.name not in sr.words(forms):continue
        path=rf.induction_space.reveal_path(cat,dec,d)
        if path:visible.append('reveal('+path+');')
    if visible:
        assign(out,'unfold visible specification',f.restore(space,'\n'.join(dict.fromkeys(visible))))


def modular(cat,d,space,out):
    def remainder(raw):
        n=fs.node(raw)
        if n is None:return None
        if n.type=='call_expression':
            entry=rf.resolve(cat,d,b.TermTypes(cat,d),space['params'],n)
            if entry:
                dec,_,args=entry
                try:
                    rhs=rf.block_value(p.arg(dec.node,'body'),dict(zip(dec.params,args)))
                    n=fs.node(rhs)
                except ValueError:return None
        pair=p.binary(n,'==') if n else None
        if not pair:return None
        a,bv=pair
        if fs.text(a)=='0':a,bv=bv,a
        if fs.text(bv)!='0':return None
        op=p.binary(p.unwrap(a),'%')
        return tuple(map(fs.text,op)) if op else None
    facts=[pair for q in space['pre'] if (pair:=remainder(q))]
    if not facts:return
    lib='vstd::arithmetic::div_mod::'
    def integer(x):return '(('+x+') as int)'
    for clause in f.clauses(d,'ensures'):
        pair=remainder(fs.text(clause))
        if not pair:continue
        target,divisor=pair
        pre=[];decomp=[]
        for a,c in facts:
            ai,ci=map(integer,(a,c))
            pre.append(lib+'lemma_fundamental_div_mod('+ai+', '+ci+');')
            decomp.append('('+ai+' == ('+ai+' / '+ci+') * '+ci+')')
        def quotient(x,seen):
            if x==divisor:return '1int'
            if x in seen:return None
            for a,c in facts:
                if a!=x:continue
                q=quotient(c,seen|{x})
                if q:return '(('+integer(a)+' / '+integer(c)+') * '+q+')'
            n=fs.node(x)
            if n is None:return None
            if n.type=='type_cast_expression':return quotient(fs.text(p.arg(n,'value')),seen|{x})
            for op in ('+','-','*'):
                ab=p.binary(n,op)
                if not ab:continue
                a,c=map(fs.text,ab)
                qa=quotient(a,seen|{x});qc=quotient(c,seen|{x})
                if op=='*' and qa:return '('+qa+' * '+integer(c)+')'
                if op=='*' and qc:return '('+integer(a)+' * '+qc+')'
                if qa and qc:return '('+qa+' '+op+' '+qc+')'
            return None
        q=quotient(target,set())
        if not q:continue
        ai,di=map(integer,(target,divisor))
        eq=ai+' == ('+q+') * '+di
        casts=[]
        n=fs.node(target)
        if n and n.type=='type_cast_expression':
            casts.append(ai+' == ('+fs.text(p.arg(n,'value'))+')')
        assumptions=decomp+casts
        code=pre+[assert_expr(v) for v in assumptions]
        last=lib+'lemma_fundamental_div_mod_converse_mod('+ai+', '+di+', '+q+', 0);'
        for bridge in ('assert('+eq+') by (nonlinear_arith) requires '+', '.join(assumptions)+';',assert_expr(eq)):
            assign(out,'transport a factor through the arithmetic expression',f.restore(space,'\n'.join(code+[bridge,last])))


def constants(cat,d,space,out):
    if space['params']:return
    goals=[fs.text(n) for n in f.clauses(d,'ensures')]
    root=d.node
    while root.parent is not None:root=root.parent
    const={};alias={};types={}
    for n in p.rep.walk(root):
        if n.type!='const_item':continue
        name=p.arg(n,'name');typ=p.arg(n,'type')
        if name is None or typ is None:continue
        name=fs.text(name);types[name]=fs.text(typ)
        at=n.prev_named_sibling
        if at is not None and at.type=='attribute_item':
            m=re.search(r'when_used_as_spec\((\w+)\)',fs.text(at))
            if m:alias[name]=m[1]
        init=next((v for v in n.named_children if v.type=='const_assign_or_spec'),None)
        if init is not None and fs.text(init).startswith('='):
            const[name]=fs.text(init).lstrip('= ').rstrip('; ')
    ax=[dec for dec in cat.decls if not dec.library and not dec.params and re.search(rb'\baxiom\s+fn\b',dec.node.text[:120])]
    for goal in goals:
        base=subst(goal,alias)
        if not sr.words(base)&const.keys():continue
        opaque_names=set().union(*(sr.words(fs.text(n)) for dec in ax for n in f.clauses(dec,'ensures')))
        rhs=subst(base,{k:v for k,v in const.items() if k not in opaque_names})
        bind=[k for k in types if k in opaque_names and k in sr.words(rhs)]
        if not bind or len(bind)>3:continue
        env={k:'local_word'+str(i) for i,k in enumerate(bind)}
        lemmas=[dec for dec in ax if any(sr.words(fs.text(n))&set(bind) for n in f.clauses(dec,'ensures'))]
        guards=[subst(fs.text(n),env) for dec in lemmas for n in f.clauses(dec,'ensures')]
        form='forall|'+', '.join(v+': '+types[k] for k,v in env.items())+'| '+f.conjunction(guards)+' ==> ('+subst(rhs,env)+')'
        calls=[dec.name+'();' for dec in lemmas]
        code=calls+['assert('+form+') by (bit_vector);',assert_expr(rhs)]
        local=calls+['let '+v+' = '+k+';' for k,v in env.items()]
        local+=['assert('+subst(rhs,env)+') by (bit_vector) requires '+', '.join(guards)+';',assert_expr(rhs)]
        assign(out,'specialize a bit-vector interval at a symbolic constant',f.restore(space,'\n'.join(local)))
        assign(out,'abstract constant inputs before bit-vector elimination',f.restore(space,'\n'.join(code)))


def collections(cat,d,space,out):
    post=[fs.text(n) for n in f.clauses(d,'ensures')]
    pieces=[]
    for fac in space['factors']:
        texts=[fac['goal'],*fac['guards']]
        seen=set()
        for raw in texts:
            root=fs.node(raw)
            if root is None:continue
            for n in p.rep.walk(root):
                if n.type!='call_expression':continue
                fun=p.arg(n,'function')
                if fun.type!='field_expression' or fs.text(p.arg(fun,'field'))!='map':continue
                col=fs.text(p.arg(fun,'value'));args=p.arg(n,'arguments').named_children
                if len(args)!=1:continue
                # Recover the image type from the local function-valued binder.
                funarg=fs.text(args[0]);ty={**space['params'],**fac['bind']}.get(funarg,'')
                if '->' not in ty:continue
                sides=next((ab for op in ('==','=~=','===') if (ab:=p.binary(root,op))),None)
                if not sides:continue
                a,c=map(fs.text,sides);v='local_element'
                support='('+col+').lemma_map_contains('+funarg+', '+v+');'
                finite=re.fullmatch(r'set!\s*\[(.+)\]',col)
                argtype=re.fullmatch(r'spec_fn\(([^,]+)\)\s*->.*',ty)
                if finite and argtype:
                    u='local_preimage'
                    condition='('+col+').contains('+u+') && '+v+' == '+funarg+'('+u+')'
                    for entry in finite[1].split(','):
                        entry=entry.strip()
                        if not entry:continue
                        support+='\nif '+v+' == '+funarg+'('+entry+') { assert(('+col+').contains('+entry+')); assert(exists |'+u+': '+argtype[1]+'| '+condition+'); }'
                    support+='\nif ('+fs.text(n)+').contains('+v+') { let '+u+' = choose |'+u+': '+argtype[1]+'| '+condition+'; assert(('+c+').contains('+v+')); }'
                code='assert forall|'+v+': '+ty.split('->')[-1].strip()+'| ('+a+').contains('+v+') == ('+c+').contains('+v+') by {\n'+support+'\n}'
                code+='\nassert(('+a+') =~= ('+c+'));'
                if code not in seen:
                    pieces.append(f.wrap(fac,code));seen.add(code)
    if pieces:assign(out,'compare image sets pointwise under the caller binder',f.restore(space,'\n'.join(pieces)))
    msets=[k for k,v in space['params'].items() if v.startswith('Multiset<')]
    if not msets:return
    raw=' '.join(post);proofs=[v for v in cat.decls if not v.library and v.mode=='proof' and v is not d and len(v.params)==1 and not v.result]
    for ms in msets:
        fn=next((k for k,v in space['params'].items() if '-> bool' in v and ms+'.filter('+k+')' in raw.replace(' ','')),None)
        if not fn:continue
        sub=ms+'.filter('+fn+')';ty=space['params'][ms][9:-1]
        calls=[v.name+'('+sub+');' for v in proofs if next(iter(v.params.values())).startswith('Multiset<')]
        value='local_element';filtered='('+sub+').count('+value+')'
        orig=ms+'.count('+value+')'
        rel=filtered+' == (if '+fn+'('+value+') { '+orig+' } else { 0 })'
        ax='vstd::multiset::axiom_filter_count('+ms+', '+fn+', '+value+');'
        prop='assert forall |'+value+': '+ty+'| '+rel+' by { '+ax+' }'
        support='assert forall |'+value+': '+ty+'| (('+filtered+' == 0) == !('+ms+'.contains('+value+') && '+fn+'('+value+'))) by { '+ax+' }'
        cases=[]
        for clause in f.clauses(d,'ensures'):
            ab=p.binary(clause,'==') or p.binary(clause,'<==>')
            if not ab:continue
            for lhs,rhs in (ab,tuple(reversed(ab))):
                q=quant(p.unwrap(rhs))
                if not q or len(q[0])!=1:continue
                pred=fs.replace(q[1],{next(iter(q[0])):value})
                z=fs.text(lhs);qtext=fs.text(rhs)
                universal='assert forall |'+value+': '+ty+'| '
                cases.append('if '+z+' { '+universal+pred+' by { '+ax+' '+assert_expr(filtered+' == 0')+' } }')
                cases.append('if '+qtext+' { '+universal+filtered+' == 0 by { '+assert_expr(pred)+' '+ax+' } }')
        for lines in ([*calls,*cases],[*calls,prop,support],calls,[*calls,prop]):
            assign(out,'transport an aggregate into point counts',f.restore(space,'\n'.join(lines)))


def anchors(space):
    # Instantiate quantified caller facts at boundary terms, in particular an empty domain or its first key.
    result=[]
    for raw in space['pre']:
        n=fs.node(raw);q=quant(n)
        if not q or not fs.text(n).startswith('forall') or len(q[0])!=1:continue
        k,ty=next(iter(q[0].items()))
        if ty not in ('nat','int','usize'):continue
        terms=['0']+[v for v,t in space['params'].items() if t==ty]
        result.extend(assert_expr(fs.replace(q[1],{k:x})) for x in terms)
    return '\n'.join(result)


def returns(cat,d,space,out):
    if not d.result or not space['witness']:return
    original=list(space['params'])
    roots=[v for v in cat.decls if not v.library and v.mode=='proof' and v is not d and v.result and not v.kind]
    for dec in roots:
        if len(dec.params)>7:continue
        form=list(dec.params);opts=[]
        for k,ty in dec.params.items():
            vals=[n for n,typ in space['params'].items() if typ==ty]
            if ty.startswith(('Set<','Map<','Seq<')):vals.insert(0,ty.split('<')[0]+'::empty()')
            if ty in ('int','nat','usize'):vals.insert(0,'0')
            if k in original and space['params'][k]==ty:vals.insert(0,k)
            opts.append(list(dict.fromkeys(vals))[:4])
        rnode=p.arg(dec.node,'return_type')
        if rnode is None or rnode.type!='named_return_type':continue
        result_name=fs.text(rnode.named_children[0])
        if dec.result!=d.result:
            # Vary the unshared slots first when several exact matches are available.
            for args in islice(product(*opts),64):
                env=dict(zip(form,args));env[result_name]='local_result'
                for post in f.clauses(dec,'ensures'):
                    q=quant(post)
                    if not q or not fs.text(post).startswith('exists') or len(q[0])!=1:continue
                    k,ty=next(iter(q[0].items()));env[k]='local_other'
                    decl='local_other'+(': '+ty if ty else '')
                    code='let local_result = '+dec.name+'('+', '.join(args)+');\nlet local_other = choose |'+decl+'| '+fs.replace(q[1],env)+';'
                    for pair in ('(local_other, local_result)','(local_result, local_other)'):
                        assign(out,'consume scalar result and open its existential postcondition','{\n'+anchors(space)+'\n'+code+'\n'+pair+'\n}')
            continue
        # Split on whether a chosen boundary key participates in the caller's witness.
        ret=p.arg(d.node,'return_type');rn=fs.text(ret.named_children[0]);ty=d.result
        tup=re.fullmatch(r'\(\s*(\w+)\s*,\s*(\w+)\s*\)',ty)
        if not tup or tup[1]!=tup[2]:continue
        post=' && '.join('('+fs.text(n)+')' for n in f.clauses(d,'ensures'))
        for m,mt in space['params'].items():
            if not mt.startswith('Map<'):continue
            for pivot,pt in space['params'].items():
                if pt!=tup[1]:continue
                witness='local_key'
                copy=subst(post,{rn:'('+witness+', '+pivot+')'})
                alias=re.search(r'let\s*\(\s*(\w+)\s*,\s*(\w+)\s*\)\s*=\s*'+re.escape(rn)+r'\s*;\s*(.+?)\s*\}',post)
                if alias:copy=subst(alias[3],{alias[1]:witness,alias[2]:pivot})
                cond='exists |'+witness+': '+pt+'| '+copy
                start='if '+cond+' { let '+witness+' = choose |'+witness+': '+pt+'| '+copy+'; ('+witness+', '+pivot+') } else {'
                opts=[]
                for k,tt in dec.params.items():
                    if tt==mt:opts.append([m+'.remove('+pivot+')'])
                    else:
                        vals=([k] if space['params'].get(k)==tt else [])+[m+'['+pivot+']']
                        vals.extend(v for v,typ in space['params'].items() if typ==tt)
                        opts.append(list(dict.fromkeys(vals))[:4])
                for args in islice(product(*opts),32):
                    env=dict(zip(form,args));req=[assert_expr(fs.replace(n,env)) for n in f.clauses(dec,'requires')]
                    call=dec.name+'('+', '.join(args)+')'
                    for lines in (req,[]):
                        assign(out,'split a tuple witness and transport it across a removed map entry',
                               '{\n'+anchors(space)+'\n'+start+'\n'+'\n'.join(lines)+'\n'+call+'\n}\n}')
    # All options are verified at the original target, including uniform typing of the chosen tuple.


def prepare(cat,d,raw):
    space=f.build(cat,d)
    if not space:return None
    out={}
    for build in (opaque,modular,constants,collections,returns):
        build(cat,d,space,out)
    return space,out
