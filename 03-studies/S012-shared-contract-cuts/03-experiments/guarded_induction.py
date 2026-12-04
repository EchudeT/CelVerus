"""Infer a caller induction step from two occurrences of the same relation.

A quantified Horn premise relates its antecedent and consequent. A public
specification relates the arguments on entry to those on a guarded recursive
edge. Both become the same object before any model question is constructed.
"""
from dataclasses import dataclass
import re

import branch_contract_search as branch
import witness_index as terms

p,fs,sr=branch.p,branch.fs,branch.sr
clauses=branch.clauses


@dataclass(frozen=True)
class Step:
    parameter:str
    previous:str
    guard:str
    measure:str
    support:tuple
    base:tuple
    origin:str


def induction_metric(target,param):
    ty=target.params[param]
    if ty in ('nat','int','usize','u8','u16','u32','u64'):
        return param
    if ty.startswith('Seq<'):
        return param+'.len()'
    return ''


def invert(head,old,goal,binder,target):
    """Align P(f(z)), P(z), P(i); invert one positive integral translation."""
    if head==old:
        return {} if head==goal else None
    if old==('$'+binder,) and len(goal)==1 and goal[0] in target.params:
        if len(head)==3 and head[0]=='+' and old in head[1:]:
            step=head[2] if head[1]==old else head[1]
            if len(step)==1 and step[0].isdigit() and 0<int(step[0])<2**32:
                return {goal[0]:int(step[0])}
        return None
    if not (head[0]==old[0]==goal[0] and len(head)==len(old)==len(goal)):
        return None
    found={}
    for a,b,c in zip(head[1:],old[1:],goal[1:]):
        part=invert(a,b,c,binder,target)
        if part is None or any(k in found and found[k]!=v for k,v in part.items()):
            return None
        found.update(part)
    return found


def conjuncts(node):
    parts=p.binary(node,'&&')
    if parts:
        for v in parts:
            yield from conjuncts(v)
    elif node.type=='big_and_expression':
        for v in node.named_children:
            if v.type not in sr.COMMENTS:
                yield from conjuncts(v)
    else:
        yield node


def horn_steps(d,goal):
    wanted=terms.term(goal)
    for premise in clauses(d,'requires'):
        for fact in conjuncts(premise):
            if fact.type!='quantifier_expression' or not fact.text.lstrip().startswith(b'forall'):
                continue
            params=next((c for c in fact.named_children if c.type=='closure_parameters'),None)
            names=sr.parameters(params) if params else {}
            pair=p.binary(p.arg(fact,'body'),'==>')
            if len(names)!=1 or not pair or len(fact.text)>2400:
                continue
            z=next(iter(names))
            conditions=list(conjuncts(pair[0]))
            head=terms.term(pair[1],names)
            for before in conditions:
                found=invert(head,terms.term(before,names),wanted,z,d)
                if not found or len(found)!=1:
                    continue
                param,n=next(iter(found.items()))
                ty=d.params[param]
                if induction_metric(d,param)!=param or (names[z] and names[z]!=ty):
                    continue
                prev=f'(({param} - {n}) as {ty})'
                support=tuple(fs.replace(v,{z:prev}) for v in conditions if v!=before)
                identities=[]
                if n==1:
                    for expr in branch.walk_expressions(goal):
                        app=branch.application(expr)
                        if app and app[2] and any(fs.text(a)==param for a in app[1][1:]):
                            identities.append(fs.replace(expr,{param:'0'})+' == '+fs.text(app[1][0]))
                yield Step(param,prev,f'{param} >= {n}',param,support,tuple(identities[:2]),'quantified contract')


def spec_application(node):
    if node.type!='call_expression':
        return None
    fn=p.arg(node,'function')
    if fn.type=='generic_function':
        fn=p.arg(fn,'function')
    _,args=p.call(node)
    if fn.type=='field_expression':
        return fs.text(p.arg(fn,'field')),[p.arg(fn,'value'),*args],True
    if fn.type in ('identifier','scoped_identifier'):
        return fs.text(fn),args,False
    return None


def resolve(cat,caller,name,arity,method):
    short=name.split('::')[-1]
    ds=[d for d in cat.byname.get(short,()) if not d.library and d.mode=='spec' and len(d.params)==arity
        and ('self' in d.params)==method and p.arg(d.node,'body') is not None]
    if method:
        ds=[d for d in ds if d.owner==caller.owner and d.module==caller.module]
    elif '::' in name:
        suffix=name.removeprefix('crate::')
        ds=[d for d in ds if d.key==suffix or d.key.endswith('::'+suffix)]
    else:
        local=[d for d in ds if d.module==caller.module]
        ds=local or ds
    if len(ds)!=1:
        return None
    d=ds[0]
    if d.module!=caller.module:
        header=d.node.text[:p.arg(d.node,'body').start_byte-d.node.start_byte]
        if not(d.public and re.search(rb'\bopen\b',header) and cat.call_owner(d,caller)):
            return None
    return d


def guarded_calls(node,env,guards=()):
    if node.type in sr.BINDERS|{'match_expression','loop_expression','while_expression','for_expression'}:
        return
    if node.type=='block':
        env=env.copy()
        for child in node.named_children:
            if child.type=='let_declaration':
                name=p.arg(child,'pattern')
                rhs=p.arg(child,'value')
                if rhs is None or name is None or name.type!='identifier' or fs.text(name) in env:
                    return
                yield from guarded_calls(rhs,env,guards)
                env[fs.text(name)]=fs.replace(rhs,env)
            else:
                yield from guarded_calls(child,env,guards)
        return
    if node.type=='if_expression':
        cond=p.arg(node,'condition')
        if cond.type=='let_condition' or len(guards)>=5:
            return
        condition=fs.replace(cond,env)
        yield from guarded_calls(p.arg(node,'consequence'),env,(*guards,condition))
        alt=p.arg(node,'alternative')
        if alt is not None:
            yield from guarded_calls(alt,env,(*guards,'!('+condition+')'))
        return
    app=spec_application(node)
    if app:
        name,args,method=app
        yield name,[fs.replace(n,env) for n in args],method,guards
    for child in node.named_children:
        yield from guarded_calls(child,env,guards)


def definition_steps(cat,d,goal):
    work=[]
    for node in branch.walk_expressions(goal):
        if app:=spec_application(node):
            name,args,method=app
            work.append((d,name,tuple(map(fs.text,args)),method,(),0))
    visited=set()
    while work and len(visited)<24:
        caller,name,actual,method,guards,depth=work.pop(0)
        spec=resolve(cat,caller,name,len(actual),method)
        key=(spec,actual,guards)
        if not spec or key in visited:
            continue
        visited.add(key)
        body=p.arg(spec.node,'body')
        if len(body.text)>3600:
            continue
        for n,values,m,conditions in guarded_calls(body,dict(zip(spec.params,actual)),guards):
            callee=resolve(cat,spec,n,len(values),m)
            if callee is not spec:
                if callee and depth<2 and len(work)<32 and max(map(len,values),default=0)<160:
                    work.append((spec,n,tuple(values),m,conditions,depth+1))
                continue
            changed=[(a,b) for a,b in zip(actual,values) if a!=b]
            if len(changed)!=1 or not conditions:
                continue
            param,prev=changed[0]
            if param not in d.params or actual.count(param)!=1 or len(prev)>180:
                continue
            measure=induction_metric(d,param)
            if measure:
                condition=' && '.join('('+c+')' for c in conditions)
                if len(condition)<=320:
                    yield Step(param,prev,condition,measure,(),(),'specification recurrence')


def build(cat,d):
    if not d or d.mode!='proof' or d.result or p.arg(d.node,'body') is None:
        return None
    groups=[]
    posts=clauses(d,'ensures')
    for goal in posts:
        try:
            for step in (*horn_steps(d,goal),*definition_steps(cat,d,goal)):
                if step not in groups and len(groups)<8:
                    groups.append(step)
        except ValueError:
            continue
    if not groups:
        return None
    groups.sort(key=lambda s:(len(s.guard)+len(s.previous),s.parameter,s.previous))
    labels=[f'if {s.guard}, {s.parameter} <- {s.previous}' for s in groups]
    goal=' && '.join(map(fs.text,posts))
    question=branch.lifted.search.local_question(goal,labels)
    if question:
        question=question.replace('facts to carry into the next lemma call','guarded induction transitions for this goal')
    body=p.arg(d.node,'body')
    return dict(target=d,goal=goal,groups=groups,question=question,space=dict(region=(body.start_byte,body.end_byte)))


def programs(graph,selected=()):
    d=graph['target']
    name=('Self::' if d.kind and 'self' not in d.params else '')+d.name
    generic=p.arg(d.node,'type_parameters')
    if generic is not None and d.generics and all(c.type in ('type_parameter','line_comment','block_comment') for c in generic.named_children):
        name+='::<'+', '.join(d.generics)+'>'
    seen=set()
    ids=selected or list(range(min(2,len(graph['groups']))))
    for use_facts in (False,True):
        for i in ids:
            step=graph['groups'][i]
            env={k:step.previous if k==step.parameter else k for k in d.params}
            call=branch.call_text(name,d.params,env)
            facts='\n'.join('assert('+f+');' for f in step.support) if use_facts else ''
            base='\n'.join('assert('+f+');' for f in step.base) if use_facts else ''
            metric='' if clauses(d,'decreases') else 'decreases '+step.measure+',\n'
            def block(ih,helpers):
                return metric+'{\nif '+step.guard+' {\n'+(call if ih else '')+'\n'+(facts if helpers else '')+'\n} else {\n'+(base if helpers else '')+'\n}\n}'
            body=block(True,True)
            if body not in seen:
                seen.add(body)
                yield dict(body=body,producer=block(False,True),consumer=block(True,False),edges=1)
