"""Compile proof obligations by transporting local facts through a shared expression context."""
from dataclasses import dataclass
import re

import guarded_induction as induction

p,fs,sr,w=induction.p,induction.fs,induction.sr,induction.terms
clauses=induction.clauses


def holes(wanted,known):
    """All one-hole congruence cuts below a common, substitutive logical head."""
    while wanted[0]==known[0] and len(wanted)==len(known) and len(wanted)>1:
        different=[(x,y) for x,y in zip(wanted[1:],known[1:]) if x!=y]
        if len(different)!=1:
            return
        wanted,known=different[0]
        yield wanted,known


def ty(term,cat,caller):
    op=term[0]
    if len(term)==1:
        return caller.params.get(op,'')
    if op.startswith('as:'):
        return op[3:]
    if op.startswith('.'):
        recv=ty(term[1],cat,caller)
        if not recv:
            return ''
        defs=[d for d in cat.byname.get(op[1:],()) if not d.library and d.mode=='spec'
              and d.owner.split('<')[0]==recv.split('<')[0] and len(d.params)==len(term)-1]
        if len(defs)==1:
            return recv if defs[0].result=='Self' else defs[0].result
    if op.startswith('fn:'):
        d=induction.resolve(cat,caller,op[3:],len(term)-1,False)
        if d:
            return d.result
    return ''


def clean_type(t):
    return re.sub(r'^&(?:mut\s+)?','',t).replace(' ','')


def compatible(cat,target,rule,env,loose):
    if set(env)!=set(rule.params):
        return False
    bindings={}
    for name,term in env.items():
        expected=clean_type(rule.owner if rule.params[name]=='Self' else rule.params[name])
        actual=clean_type(ty(term,cat,target))
        if not actual:
            if not loose:
                return False
            continue
        if actual=='Self':
            actual=clean_type(target.owner)
        if expected==actual:
            continue
        # Use the same substitution for every occurrence of a generic type parameter.
        symbols=re.split(r'([A-Za-z_]\w*)',expected)
        pattern=''.join('(.+?)' if tok in rule.generics else re.escape(tok) for tok in symbols)
        match=re.fullmatch(pattern,actual)
        if not match:
            return False
        for symbol,value in zip((tok for tok in symbols if tok in rule.generics),match.groups()):
            if bindings.setdefault(symbol,value)!=value:
                return False
    return True


@dataclass(frozen=True)
class Rule:
    post:tuple
    decl:object
    path:str


@dataclass(frozen=True)
class Action:
    call:str
    needs:tuple
    fact:str


def rules(cat,target):
    found=[]
    for decl in cat.rules:
        if decl.library or decl is target or decl.result or len(decl.params)>5:
            continue
        path=cat.call_owner(decl,target)
        if not path:
            continue
        for post in clauses(decl,'ensures'):
            if len(post.text)<=2400:
                found.extend(Rule(w.term(atom,decl.params),decl,path) for atom in induction.conjuncts(post))
    return found


def instantiate(cat,target,rule,env,loose):
    d=rule.decl
    if not compatible(cat,target,d,env,loose):
        return None
    values={k:w.show(v) for k,v in env.items()}
    try:
        req=tuple(fs.replace(n,values) for n in clauses(d,'requires'))
    except ValueError:
        return None
    if any(len(r)>720 for r in req):
        return None
    name=d.name if 'self' in d.params else rule.path
    return induction.branch.call_text(name,d.params,values),req


def direct(cat,target,available,wanted):
    for rule in available:
        if rule.post[0]!=wanted[0] or len(rule.post)!=len(wanted):
            continue
        env={}
        if w.unify(rule.post,wanted,env):
            specific=any(len(a)>1 for a in rule.post[1:])
            pair=instantiate(cat,target,rule,env,specific)
            if pair:
                yield Action(*pair,w.show(wanted))


def observations(cat,target,goal):
    """Instantiate a quantified library observation by anchoring it to an equality operand."""
    for decl in cat.rules:
        if decl.library or decl is target or decl.result or len(decl.params)>5:
            continue
        path=cat.call_owner(decl,target)
        if not path:
            continue
        for post in clauses(decl,'ensures'):
            if post.type!='quantifier_expression' or not post.text.lstrip().startswith(b'forall') or len(post.text)>2200:
                continue
            bind=next((c for c in post.named_children if c.type=='closure_parameters'),None)
            if bind is None:
                continue
            names=sr.parameters(bind)
            if set(names)&decl.params.keys():
                continue
            for node in induction.branch.walk_expressions(p.arg(post,'body')):
                pattern=w.term(node,decl.params)
                if len(pattern)<2 or not pattern[0].startswith(('fn:','.','[]','field:')):
                    continue
                for operand in goal[1:]:
                    if len(operand)<2:
                        continue
                    env={}
                    if not w.unify(pattern,operand,env):
                        continue
                    pair=instantiate(cat,target,Rule(pattern,decl,path),env,True)
                    if pair:
                        yield Action(*pair,w.show(goal))


def literal(node):
    return w.term(p.unwrap(node))


def requests(goal,premises):
    yield goal
    for fact in premises:
        for left,right in holes(goal,fact):
            yield ('==',left,right)
    if goal[0]=='==' and len(goal)==3:
        yield ('==',goal[2],goal[1])


def plans(cat,d,goal,context,available):
    seen=set()
    for wanted in dict.fromkeys(requests(goal,context)):
        if len(wanted)<2:
            continue
        actions=list(direct(cat,d,available,wanted))
        if wanted[0]=='==':
            actions+=list(observations(cat,d,wanted))
        for action in actions:
            if action in seen:
                continue
            seen.add(action)
            helpers=[]
            for pre in action.needs:
                node=fs.node(pre)
                if node is not None:
                    helper=next((h for h in direct(cat,d,available,literal(node))
                                 if h.call!=action.call and not h.needs),None)
                    if helper and helper.call not in helpers:
                        helpers.append(helper.call)
            yield action,tuple(helpers)


@dataclass(frozen=True)
class Plan:
    step:object
    site:str
    action:Action
    helpers:tuple


def build(cat,d):
    if not d or d.mode!='proof' or d.result or p.arg(d.node,'body') is None:
        return None
    available=rules(cat,d)
    context=[literal(a) for v in clauses(d,'requires') for a in induction.conjuncts(v)]
    induction_graph=induction.build(cat,d)
    groups=[]
    posts=clauses(d,'ensures')
    for post in posts:
        goal=literal(post)
        if len(post.text)>2000:
            continue
        for step in (induction_graph or {}).get('groups',[])[:3]:
            for base in step.base:
                if (node:=fs.node(base)) is not None:
                    groups.extend(Plan(step,'base',a,h) for a,h in plans(cat,d,literal(node),context,available))
            previous=fs.node(fs.replace(post,{step.parameter:step.previous}))
            if previous is not None:
                groups.extend(Plan(step,'step',a,h) for a,h in plans(cat,d,goal,[*context,literal(previous)],available))
        groups.extend(Plan(None,'root',a,h) for a,h in plans(cat,d,goal,context,available))
    groups=list(dict.fromkeys(groups))
    if not groups:
        return None
    groups.sort(key=lambda g:(len(g.action.needs)-len(g.helpers),g.site!='root',len(g.action.fact),len(g.action.call),g.action.call))
    groups=groups[:8]
    goal=' && '.join(map(fs.text,posts))
    labels=[g.site+' '+g.action.call+' gives '+g.action.fact for g in groups]
    question=induction.branch.lifted.search.local_question(goal,labels)
    if question:
        question=question.replace('facts to carry into the next lemma call','proof families to transport a fact into the goal')
    body=p.arg(d.node,'body')
    return dict(target=d,groups=groups,goal=goal,question=question,space=dict(region=(body.start_byte,body.end_byte)))


def programs(graph,selected=()):
    d=graph['target']
    ids=selected or list(range(min(2,len(graph['groups']))))
    seen=set()
    for expand in (False,True):
        for i in ids:
            plan=graph['groups'][i]
            a=plan.action
            calls=[*plan.helpers] if expand else []
            if expand:
                calls.extend('assert('+f+');' for f in a.needs)
            calls.append(a.call)
            if expand:
                calls.append('assert('+a.fact+');')
            code='\n'.join(calls)
            if plan.step:
                step=plan.step
                env={k:step.previous if k==step.parameter else k for k in d.params}
                name=('Self::' if d.kind and 'self' not in d.params else '')+d.name
                ih=induction.branch.call_text(name,d.params,env)
                metric='' if clauses(d,'decreases') else 'decreases '+step.measure+',\n'
                def emit(left,right):
                    return metric+'{\nif '+step.guard+' {\n'+left+'\n} else {\n'+right+'\n}\n}'
                on_step=plan.site=='step'
                program=emit(ih+'\n'+(code if on_step else ''),'' if on_step else code)
                bare=emit(ih,'')
                only=emit(code if on_step else '','' if on_step else code)
            else:
                program='{\n'+code+'\n}'
                bare='{}'
                only=program
            if program not in seen:
                seen.add(program)
                yield dict(body=program,producer=only,consumer=bare,edges=1+len(plan.helpers))
