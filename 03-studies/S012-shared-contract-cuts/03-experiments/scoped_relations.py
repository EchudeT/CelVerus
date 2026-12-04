"""Expose universal cuts behind positive repository specifications and join their typed bindings."""
from dataclasses import dataclass
from itertools import product
import re

import path_induction as p
from system_contracts import clauses
from witness_index import flat

IDENT = re.compile(r'[A-Za-z_]\w*')
COMMENTS = {'line_comment','block_comment'}
BINDERS = {'quantifier_expression','closure_expression','choose_expression'}
MAX_DEPTH = 4
MAX_NODES = 96
MAX_SCOPES = 12


def words(text):
    return set(IDENT.findall(text))


def compact(text):
    return ' '.join(text.split())


def parameters(node):
    result = {}
    for x in node.named_children:
        if x.type=='parameter':
            result[flat(p.arg(x,'pattern'))] = flat(p.arg(x,'type'))
        elif x.type=='identifier':
            result[flat(x)] = ''
        else:
            return {}
    return result if all(IDENT.fullmatch(k) for k in result) else {}


def render(node, env):
    """Apply an environment once at lexical leaves. Refuse substitutions that would capture."""
    edits = []
    def walk(n, local):
        if n.type in COMMENTS:
            edits.append((n.start_byte,n.end_byte,b' '))
            return
        if n.type in ('identifier','self','type_identifier'):
            key = p.txt(n)
            if key in local:
                edits.append((n.start_byte,n.end_byte,local[key].encode()))
            return
        if n.type in BINDERS:
            params = next((c for c in n.named_children if c.type=='closure_parameters'),None)
            if params is None:
                raise ValueError('unresolved binder')
            bound = parameters(params)
            local = {k:v for k,v in local.items() if k not in bound}
            if any(words(value)&bound.keys() for value in local.values()):
                raise ValueError('substitution crosses a shadowed name')
            for child in n.named_children:
                if child!=params:
                    walk(child,local)
            return
        for c in n.named_children:
            walk(c,local)
    walk(node,env)
    out = node.text
    for lo,hi,value in reversed(edits):
        out = out[:lo-node.start_byte]+value+out[hi-node.start_byte:]
    return compact(out.decode())


def infer_types(pattern, value, generics):
    left = re.findall(r'\w+|[^\w\s]',pattern)
    right = re.findall(r'\w+|[^\w\s]',value)
    if len(left)!=len(right) or any(a!=b and a not in generics for a,b in zip(left,right)):
        return {}
    return {a:b for a,b in zip(left,right) if a in generics}


@dataclass
class Quant:
    bind: dict
    antecedent: str
    conclusion: str
    path: tuple

    def formula(self):
        return '('+self.antecedent+') ==> ('+self.conclusion+')' if self.antecedent else self.conclusion


def positive_scopes(cat,target,kind, *, max_depth=MAX_DEPTH, max_nodes=MAX_NODES, max_scopes=MAX_SCOPES):
    captures = []
    aliases = {}
    used = words(' '.join(p.txt(n) for k in ('requires','ensures') for n in clauses(target,k)))
    used.update(target.params)
    counter = 0
    def fresh():
        nonlocal counter
        while True:
            name = 'scope_v'+str(counter)
            counter += 1
            if name not in used:
                used.add(name)
                return name

    def unfold(n, env, scope, known, depth, path, trail):
        nonlocal visited
        if visited>=max_nodes or len(captures)>=max_scopes:
            return
        visited += 1
        n = p.unwrap(n)
        if n.type=='block':
            children = [c for c in n.named_children if c.type not in COMMENTS]
            if len(children)==1:
                unfold(children[0],env,scope,known,depth,path,trail)
            return
        if n.type=='big_and_expression' or p.binary(n,'&&'):
            for c in n.named_children:
                if c.type not in COMMENTS:
                    unfold(c,env,scope,known,depth,path,trail)
            return
        if n.type=='quantifier_expression' and n.text.lstrip().startswith(b'forall'):
            binder = next((c for c in n.named_children if c.type=='closure_parameters'),None)
            if binder is None:
                return
            original = parameters(binder)
            if not 1<=len(original)<=4:
                return
            names = {name:fresh() for name in original}
            typed = {names[k]:IDENT.sub(lambda m:env.get(m[0],m[0]),ty) for k,ty in original.items()}
            local = {**env,**names}
            body = p.arg(n,'body')
            sides = p.binary(body,'==>')
            captures.append(Quant(typed,render(sides[0],local) if sides else '',
                                  render(sides[1] if sides else body,local),path))
            return
        if n.type!='call_expression' or depth>=max_depth:
            return
        fn = p.arg(n,'function')
        _,args = p.call(n)
        method = fn.type=='field_expression'
        head = flat(p.arg(fn,'field')) if method else flat(fn).split('::<')[0].split('::')[-1]
        actual = ([p.arg(fn,'value')] if method else [])+list(args)
        candidates = [d for d in cat.byname.get(head,()) if not d.library and d.mode=='spec'
                      and len(d.params)==len(actual) and ('self' in d.params)==method
                      and (d.module==target.module or (d.public and cat.call_owner(d,target)))]
        rendered = [render(a,env) for a in actual]
        if method:
            ty = known.get(rendered[0].strip('()'),'').removeprefix('&').strip()
            if ty=='Self':
                ty=target.owner
            typed = [d for d in candidates if d.owner.split('<')[0]==ty.split('<')[0]]
            candidates = typed or candidates
        elif '::' in flat(fn) and head not in (flat(fn),):
            qual = flat(fn).split('::<')[0].removeprefix('crate::')
            choices=[d for d in candidates if d.key.endswith(qual)]
            candidates=choices or candidates
        else:
            local=[d for d in candidates if d.module==scope.module and not d.owner]
            candidates=local or candidates
        if len(candidates)!=1:
            return
        d=candidates[0]
        body=p.arg(d.node,'body')
        if not body or d.key in trail or (d.module!=target.module and b'open' not in d.node.text[:body.start_byte-d.node.start_byte]):
            return
        label=render(n,env)
        if len(label)>420:
            return
        local={}
        for (formal,pattern),value in zip(d.params.items(),rendered):
            ty=known.get(value.strip('()'),'')
            if ty:
                local.update(infer_types(pattern,ty,d.generics))
            local[formal]=value if IDENT.fullmatch(value) else '('+value+')'
        unfold(body,local,d,known,depth+1,(*path,label),trail|{d.key})

    for n in clauses(target,kind):
        visited=0
        try:
            unfold(n,{},target,target.params,0,(),set())
        except ValueError:
            continue
    for q in captures:
        aliases.setdefault((tuple(q.bind.items()),q.formula(),q.path),q)
    return list(aliases.values())


def substitute(text,values):
    # The keys are fresh names allocated in the quantified expression.
    return IDENT.sub(lambda m:values.get(m[0],m[0]),text)


def comparable(a,b):
    norm=lambda s:re.sub(r'\s+','',s).removeprefix('&')
    return not a or not b or norm(a)==norm(b)


def evidence(goal,base,pre):
    options=[]
    for j,q in enumerate(pre):
        domain=[]
        for name,ty in q.bind.items():
            choices=[k for k,v in base.items() if comparable(v,ty)]
            domain.append(choices[:8])
        rows=[]
        for assignment in product(*domain):
            subst=dict(zip(q.bind,assignment))
            concrete=substitute(q.formula(),subst)
            if len(concrete)>770:
                continue
            overlap=len(words(concrete)&words(goal))
            relations=len(set(re.findall(r'\.\w+',goal))&set(re.findall(r'\.\w+',concrete)))
            active=sum(value in words(goal) for value in assignment)
            rank=3*relations+overlap+3*active+len(set(assignment))
            rows.append((rank,assignment,concrete))
            if len(rows)>=96:
                break
        rows.sort(key=lambda r:(-r[0],len(r[2]),r[1]))
        if rows:
            options.append((rows[0][0],j,q,rows[:24]))
    return sorted(options,key=lambda item:(-item[0],len(item[2].path),item[1]))[:6]


def assertions(lines):
    return '\n'.join('assert('+line+');' for line in dict.fromkeys(lines))


def introduced(q,inner):
    binder=', '.join(k+(': '+v if v else '') for k,v in q.bind.items())
    prop='('+q.antecedent+') implies ('+q.conclusion+')' if q.antecedent else '('+q.conclusion+')'
    return 'assert forall |'+binder+'| '+prop+' by {\n'+inner+'\n}'


def build(cat,target):
    if target.mode!='proof':
        return None
    pre=positive_scopes(cat,target,'requires')
    goals=positive_scopes(cat,target,'ensures')
    if not (pre or goals):
        return None
    parts=[compact(p.txt(n)) for n in clauses(target,'ensures') if n.type not in COMMENTS]
    if not parts:
        return None
    global_goal=' && '.join('('+x+')' for x in parts)
    contexts=[]
    # A single pointwise proof may use several premises at the same observer.
    for q in [None,*goals]:
        goal=q.formula() if q else global_goal
        values={**target.params,**(q.bind if q else {})}
        families=evidence(goal,values,pre)
        contexts.append((q,families))
    def plan(width,expose,choice=None):
        def payload(context, families):
            lines=[]
            for _,j,quant,rows in families:
                if choice and choice[:2]==(context,j):
                    _,_,role,value=choice
                    rows=[r for r in rows if r[1][role]==value]
                if expose:
                    lines.extend(quant.path)
                lines.extend(r[2] for r in rows[:width])
            return assertions(lines)
        lines=[]
        for i,(q,families) in enumerate(contexts):
            inner=payload(i,families)
            if q:
                lines.append(introduced(q,inner))
            elif inner:
                lines.append(inner)
        return '{\n'+'\n'.join(lines)+'\n}' if lines else None
    core=list(dict.fromkeys(b for w,ex in [(0,False),(1,False),(2,True),(4,True)] if (b:=plan(w,ex))))
    axes=[]
    for i,(goal,families) in enumerate(contexts):
        focus=goal.formula() if goal else global_goal
        for relevance,j,quant,rows in families:
            for role,key in enumerate(quant.bind):
                values=list(dict.fromkeys(row[1][role] for row in rows))
                if len(values)<2:
                    continue
                choices=values[:3]
                brief=IDENT.sub(lambda m:'X' if m[0]==key else m[0],quant.formula())
                prompt='Pick the binding for X that connects the premise to the goal. Other arguments are enumerated.\nGoal: '+focus+'\nPremise: '+brief+'\n'
                prompt+='\n'.join(f'{k}. X = {val}' for k,val in enumerate(choices))
                prompt+='\nReply only {"pivot":NUMBER} or {"abstain":true}.'
                if len(prompt)>900:
                    continue
                axes.append((relevance,int(bool(goal)),len(choices),-len(prompt),i,j,role,choices,prompt))
    if not core:
        return None
    family=None
    if axes:
        _,_,_,_,i,j,role,choices,prompt=max(axes,key=lambda a:a[:4])
        menu={v:list(dict.fromkeys(plan(w,True,(i,j,role,v)) for w in (1,2,4))) for v in choices}
        if len({tuple(v) for v in menu.values()})>1:
            family=dict(prompt=prompt,order=choices,default=choices[0],options=menu)
    common = plan(0,False)
    return dict(core=core,common=[common] if common else [],family=family,premises=len(pre),goals=len(goals))
