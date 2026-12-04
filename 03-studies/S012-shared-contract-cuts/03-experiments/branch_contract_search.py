"""Compile the decision tree of a visible specification into lexical sites for contract calls."""
from collections import defaultdict
from dataclasses import dataclass

import lifted_context_search as lifted

p, fs, sr = lifted.p, lifted.fs, lifted.sr
clauses = lifted.search.ground.clauses


def application(node):
    if node.type != 'call_expression':
        return None
    fn = p.arg(node, 'function')
    _, args = p.call(node)
    if fn.type == 'field_expression':
        receiver = p.arg(fn, 'value')
        return fs.text(p.arg(fn, 'field')), [receiver, *args], True
    if fn.type in ('identifier', 'scoped_identifier'):
        return fs.text(fn), args, False
    return None


def walk_expressions(node):
    if node.type in sr.BINDERS or node.type in ('block','match_expression','if_expression'):
        return
    yield node
    for child in node.named_children:
        yield from walk_expressions(child)


@dataclass(frozen=True)
class Interface:
    decl: object
    variables: tuple
    post: str


class Interfaces:
    def __init__(self, cat, *, inherit_measure=False, rank_progress=False):
        self.cat = cat
        self.inherit_measure = inherit_measure
        self.rank_progress = rank_progress
        self.index = defaultdict(list)
        for rule in cat.rules:
            if rule.library or rule.result:
                continue
            for post in clauses(rule,'ensures'):
                for expr in walk_expressions(post):
                    app = application(expr)
                    if not app:
                        continue
                    name, args, method = app
                    variables = tuple(fs.text(a) for a in args)
                    if set(variables) != set(rule.params) or len(variables) != len(rule.params):
                        continue
                    if method and variables[0] != 'self':
                        continue
                    entry = Interface(rule,variables,fs.text(post))
                    if entry not in self.index[name,method]:
                        self.index[name,method].append(entry)


@dataclass
class Site:
    induction: list
    calls: dict


def call_text(name, params, env):
    receiver = '(' + env['self'] + ').' if 'self' in params else ''
    args = ', '.join(env[k] for k in params if k != 'self')
    return receiver + name + '(' + args + ');'


def tree(engine, target, spec, env, goal):
    body = p.arg(spec.node,'body')
    nodes=list(p.rep.walk(body))
    if len(nodes)>800 or not any(n.type=='match_expression' for n in nodes):
        return None
    # Preserve the original pattern binders. Discard substitutions that would capture caller values.
    for n in nodes:
        if n.type in ('match_arm','let_declaration','let_condition'):
            pattern=p.arg(n,'pattern')
            if pattern is not None and sr.words(fs.text(pattern)) & (set(env)|set(target.params)):
                return None
    aliases={v:k for k,v in env.items()}
    declared=clauses(target,'decreases')
    has_measure=bool(declared)
    metric=''
    rank_terms=[fs.text(m) for m in declared]
    if engine.inherit_measure and not has_measure:
        measures=clauses(spec,'decreases')
        if measures:
            try:
                rank_terms=[fs.replace(m,env) for m in measures]
                metric='decreases '+', '.join(rank_terms)+',\n'
            except ValueError:
                return None
    recursive=has_measure or bool(metric)
    rank_params=sr.words(' '.join(rank_terms)) & target.params.keys()
    stationary=[]
    steps=[]
    labels={}
    def observe(expr):
        calls={}
        induction=[]
        for sub in walk_expressions(expr):
            app=application(sub)
            if not app:
                continue
            name, actual, method=app
            values=[fs.replace(n,env) for n in actual]
            if recursive and name.split('::')[-1]==spec.name and len(values)==len(spec.params):
                if method and fs.text(actual[0])!='self':
                    continue
                mapping={k:values[list(spec.params).index(aliases[k])] if k in aliases else k for k in target.params}
                changed={k for k,v in mapping.items() if k!=v}
                if changed:
                    statement=call_text(target.name if 'self' in target.params or not target.kind else 'Self::'+target.name,target.params,mapping)
                    if engine.rank_progress and changed.isdisjoint(rank_params):
                        stationary.append(statement)
                    else:
                        induction.append(statement)
            for rule in engine.index[name,method]:
                d=rule.decl
                if d is target:
                    continue
                path=engine.cat.call_owner(d,target)
                if method:
                    if not (path or d.kind=='trait_item'):
                        continue
                    path=d.name
                if not path:
                    continue
                mapping=dict(zip(rule.variables,values))
                stmt=call_text(path,d.params,mapping)
                guards=[fs.replace(g,mapping) for g in clauses(d,'requires')]
                guarded='if '+' && '.join('('+g+')' for g in guards)+' { '+stmt+' }' if guards else stmt
                key=(d.key,rule.post)
                calls[key]=(stmt,guarded)
                labels[key]=rule.post
        if calls or induction:
            steps.append(Site(list(dict.fromkeys(induction)),calls))

    branches=0
    def emit(n):
        nonlocal branches
        if n.type in ('block','else_clause','expression_statement'):
            for c in n.named_children:
                if c.type not in sr.COMMENTS:
                    emit(c)
        elif n.type=='let_declaration':
            expr=p.arg(n,'value')
            if expr is None:
                raise ValueError('unbound let')
            observe(expr)
            steps.append(sr.render(n,env))
        elif n.type=='if_expression':
            cond=p.arg(n,'condition')
            observe(cond)
            steps.append('if '+fs.replace(cond,env)+' {')
            emit(p.arg(n,'consequence'))
            alt=p.arg(n,'alternative')
            if alt is not None:
                steps.append('} else {')
                emit(alt)
            steps.append('}')
        elif n.type=='match_expression':
            value=p.arg(n,'value')
            observe(value)
            steps.append('match '+fs.replace(value,env)+' {')
            for arm in p.arg(n,'body').named_children:
                if arm.type in sr.COMMENTS:
                    continue
                if arm.type!='match_arm':
                    raise ValueError('unrecognized arm')
                pat=p.arg(arm,'pattern')
                branches+=1
                steps.append(sr.render(pat,env)+' => {')
                emit(p.arg(arm,'value'))
                steps.append('},')
            steps.append('}')
        else:
            observe(n)
    try:
        emit(body)
    except ValueError:
        return None
    if not 1<=branches<=24 or not any(isinstance(x,Site) for x in steps):
        return None
    ranked=sorted(labels,key=lambda k:(-len(sr.words(labels[k])&sr.words(goal)),len(labels[k]),k))
    return dict(steps=steps,keys=ranked[:8],goal=goal,labels=labels,metric=metric,stationary=stationary)


def prepare(engine, target):
    if not target or target.mode!='proof' or target.result:
        return None
    body=p.arg(target.node,'body')
    if body is None:
        return None
    plans=[]
    seen=set()
    for post in clauses(target,'ensures'):
        for expr in p.rep.walk(post):
            app=application(expr)
            if not app:
                continue
            name,args,method=app
            actual=tuple(fs.text(x) for x in args)
            if len(set(actual))!=len(actual) or not set(actual)<=target.params.keys():
                continue
            if method and actual[0]!='self':
                continue
            decls=[d for d in engine.cat.byname[name.split('::')[-1]] if d.mode=='spec' and not d.library
                   and d.module==target.module and (d.owner==target.owner if method else not d.kind or d.owner==target.owner)
                   and len(d.params)==len(actual) and p.arg(d.node,'body') is not None]
            if len(decls)!=1 or (decls[0],actual) in seen:
                continue
            spec=decls[0]
            seen.add((spec,actual))
            plan=tree(engine,target,spec,dict(zip(spec.params,actual)),fs.text(post))
            if plan:
                plans.append(plan)
            if len(plans)==3:
                break
        if len(plans)==3:
            break
    if not plans:
        return None
    pivot=max(plans,key=lambda plan:len(plan['keys']))
    options=[pivot['labels'][k] for k in pivot['keys']]
    question=lifted.search.local_question(pivot['goal'],options)
    if question:
        question=question.replace('facts to carry into the next lemma call','contracts to establish at branch-local calls')
    return dict(space=dict(region=(body.start_byte,body.end_byte)),plans=plans,pivot=pivot,
                groups=options,question=question)


def emit(plan, keys, induction, contracts, guarded):
    lines=[]
    for step in plan['steps']:
        if isinstance(step,str):
            lines.append(step)
        else:
            if induction:
                lines.extend(step.induction)
            if contracts:
                lines.extend(dict.fromkeys(step.calls[k][int(guarded)] for k in keys if k in step.calls))
    return '\n'.join(lines)


def programs(graph, selected=(), *, reserve_core=False):
    seen=set()
    schedules=[('selected',False,True),('all',False,True),('all',True,True),
               ('selected',True,True),('all',True,False)]
    core=('none',False,True)
    schedules=([core]+schedules) if reserve_core else (schedules+[core])
    for choice,guarded,induct in schedules:
        by_measure=defaultdict(list)
        for plan in graph['plans']:
            needs_metric=induct and any(isinstance(s,Site) and s.induction for s in plan['steps'])
            by_measure[plan['metric'] if needs_metric else ''].append(plan)
        for metric,plans in by_measure.items():
            program=assemble(graph,plans,selected,choice,guarded,induct,metric)
            if program['body'] not in seen and len(program['body'])<=60000:
                seen.add(program['body'])
                yield program


def assemble(graph,plans,selected,choice,guarded,induct,metric):
    bodies=[[],[],[]]
    for plan in plans:
        allkeys=plan['keys']
        order=list(selected) if plan is graph['pivot'] and selected else [0]
        keys=[]
        if choice=='all':
            keys=allkeys
        elif choice=='selected':
            keys=[allkeys[i] for i in order if i<len(allkeys)]
        for dest,(ih,calls) in zip(bodies,[(induct,True),(False,True),(induct,False)]):
            dest.append(emit(plan,keys,ih,calls,guarded))
    full,no_induction,no_contracts=(metric+'{\n'+'\n'.join(parts)+'\n}' for parts in bodies)
    return dict(body=full,producer=no_induction,consumer=no_contracts,
                edges=sum(isinstance(s,Site) for plan in plans for s in plan['steps']))
