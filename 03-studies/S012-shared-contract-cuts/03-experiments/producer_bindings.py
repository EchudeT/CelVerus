"""Align a lemma's complete precondition call with a call inside a visible specification."""
from itertools import islice, product
import re
import interface_certificates as cc

b,f,fs,p,sr=cc.b,cc.f,cc.fs,cc.p,cc.sr


def simple_call(n):
    if n is None or n.type!='call_expression':return None
    fun=p.arg(n,'function');args=p.arg(n,'arguments')
    if fun.type!='identifier':return None
    return fs.text(fun),[fs.text(v) for v in args.named_children]


def relation_graph(cat,d,space):
    if not d or d.mode!='proof' or d.result:return []
    proofs=[v for v in cat.decls if not v.library and v is not d and v.mode=='proof'
            and not v.result and not v.kind and 1<=len(v.params)<=6]
    if not proofs:return []
    surface=[*space['pre'],*(fs.text(n) for n in f.clauses(d,'ensures'))]
    pool=dict(space['params']);types=b.TermTypes(cat,d)
    for raw in reversed(surface):
        node=fs.node(raw)
        if node is None:continue
        for n in b.scopes(node):
            if n.type not in ('field_expression','call_expression','view_expression','index_expression'):continue
            expr=fs.text(n)
            if len(expr)<=170 and len(pool)<50:
                pool.setdefault(expr,types.infer(expr,space['params']))
    rules=None
    options={}
    for proof in proofs:
        for pre in f.clauses(proof,'requires'):
            head=simple_call(pre)
            if not head or set(head[1])!=set(proof.params):continue
            signature,args=head
            for wrapper in cat.decls:
                if wrapper.library or wrapper.mode!='spec' or 'self' not in wrapper.params or wrapper.owner!=d.owner:continue
                formal=[k for k in wrapper.params if k!='self']
                if not 1<=len(formal)<=2:continue
                body=p.arg(wrapper.node,'body')
                if body is None or len(body.text)>3000:continue
                for call in p.rep.walk(body):
                    actual=simple_call(call)
                    if not actual or actual[0]!=signature or len(actual[1])!=len(args):continue
                    slots=[]
                    for k in formal:
                        ty=wrapper.params[k]
                        values=[v for v,vt in pool.items() if v!='self' and vt==ty]
                        # A typed accessor argument in the caller is evidence for a bound result.
                        for raw in surface:
                            n=fs.node(raw)
                            if n is None:continue
                            for node in b.scopes(n):
                                if node.type!='call_expression':continue
                                fn=p.arg(node,'function')
                                if fn.type!='field_expression':continue
                                name=fs.text(p.arg(fn,'field'));a=p.arg(node,'arguments').named_children
                                for helper in cat.byname.get(name,()):
                                    pars=[t for key,t in helper.params.items() if key!='self']
                                    if helper.owner==d.owner and len(a)==len(pars):
                                        values.extend(fs.text(x) for x,t in zip(a,pars) if t==ty)
                        slots.append(list(dict.fromkeys(values))[:6])
                    for vals in islice(product(*slots),12):
                        env=dict(zip(formal,vals))
                        instance=dict(zip(args,[cc.subst(a,env) for a in actual[1]]))
                        command=proof.name+'('+', '.join(instance[k] for k in proof.params)+');'
                        if command in options:continue
                        if rules is None:rules=sr.positive_scopes(cat,d,'requires',max_depth=10,max_nodes=2400,max_scopes=140)
                        context={**space['params'],**{v:wrapper.params[k] for k,v in env.items()}}
                        scope='self.'+wrapper.name+'('+', '.join(vals)+')'
                        goal_words=sr.words(' '.join(surface+list(instance.values())+[scope]))
                        relevant=sorted(rules,key=lambda q:-len((sr.words(q.formula())-set(q.bind))&goal_words))[:48]
                        hints=[];paths=[]
                        for q in relevant:
                            if not q.bind:continue
                            opts=[[v for v,ty in context.items() if ty==typ and v!='self'] for typ in q.bind.values()]
                            for vv in islice(product(*opts),8):
                                ins=cc.subst(q.formula(),dict(zip(q.bind,vv)))
                                hints.append(cc.assert_expr(ins));paths.extend(q.path)
                        evidence=list(dict.fromkeys([cc.assert_expr(h) for h in paths]+hints))
                        asks=[cc.assert_expr(fs.replace(n,instance)) for n in f.clauses(proof,'requires')]
                        post=[]
                        for n in f.clauses(proof,'ensures'):
                            q=cc.quant(n)
                            if not q:continue
                            slots2=[[v for v,vt in context.items() if vt==ty] for ty in q[0].values()]
                            for vs in islice(product(*slots2),8):
                                sub={**instance,**dict(zip(q[0],vs))}
                                both=p.binary(q[1],'==>')
                                if both:post.append(cc.assert_expr(fs.replace(both[0],sub).split(' && ')[0]))
                                post.append(cc.assert_expr(fs.replace(q[1],sub)))
                        variants=[command,'\n'.join([*evidence,cc.assert_expr(scope),*asks,command,*post]),
                                  '\n'.join([*evidence,cc.assert_expr(scope),*asks,command]),
                                  '\n'.join([*evidence,command])]
                        options[command]=dict(description=wrapper.name+' on '+', '.join(vals),term=', '.join(vals),
                                              bodies=[f.restore(space,v) for v in variants])
                        if len(options)>=12:return list(options.values())
    return list(options.values())
