"""Compile a partial self-application and ask for equations linking its old and new observations."""
from dataclasses import dataclass
import re

import guarded_induction as induction
import residual_applications as app

j,p,fs,sr=app.join,app.p,app.fs,app.sr
clauses=app.clauses


def names(cat,t,fn):
    """Include renamed use-tree leaves when resolving a project spec."""
    short=fn.split('::')[-1]
    if cat.byname.get(short):
        return [short]
    raw=cat.modules.get(t.file,b'')
    paths=set()
    for use in re.finditer(rb'\buse\s+([\w:]+)::\s*\{([^{};]*)\}',raw):
        for m in re.finditer(rb'\b(\w+)\s+as\s+'+re.escape(short.encode())+rb'\b',use[2]):
            paths.add((use[1]+b'::'+m[1]).decode().removeprefix('crate::'))
    return sorted(paths)


def definition(cat,t,n):
    entry=induction.spec_application(n)
    if not entry:
        return None
    path,args,method=entry
    ds=[d for name in names(cat,t,path) for d in cat.byname.get(name.split('::')[-1],())
        if ('::' not in name or d.key==name or d.key.endswith('::'+name))
        if not d.library and d.mode=='spec' and len(d.params)==len(args)
        and method==('self' in d.params) and p.arg(d.node,'body') is not None
        and (d.module==t.module or (d.public and cat.call_owner(d,t) and 'open' in p.header(d).split('spec fn')[0].split()))]
    if len(ds)>1 and method:
        local=[d for d in ds if d.owner==t.owner and d.module==t.module]
        ds=local or ds
    if len(ds)!=1:
        return None
    d=ds[0]
    return d,dict(zip(d.params,map(fs.text,args)))


def identifier_stream(nodes):
    return sr.words(' '.join(fs.text(n) for n in nodes))


def guarded_alternatives(node,env,guards=()):
    n=p.unwrap(node)
    if n.type in sr.BINDERS:
        return
    conjunction=p.binary(n,'&&')
    if conjunction:
        yield from guarded_alternatives(conjunction[0],env,guards)
        left=app.subst(conjunction[0],env)
        if len(left)<320:
            yield from guarded_alternatives(conjunction[1],env,(*guards,left))
        return
    if n.type=='call_expression':
        hit=induction.spec_application(n)
        if hit and guards:
            name,args,method=hit
            yield name,[app.subst(a,env) for a in args],method,guards
    for c in n.named_children:
        yield from guarded_alternatives(c,env,guards)


def fragments(cat,t,roots):
    work=[(t,n,0) for n in roots]
    seen=set()
    transitions=[]
    rules=[]
    while work and len(seen)<48:
        owner,expr,depth=work.pop(0)
        for x in j.subterms(expr):
            if x.type!='call_expression' or not (result:=definition(cat,owner,x)):
                continue
            d,env=result
            key=(d,tuple(env.values()))
            if key in seen:
                continue
            seen.add(key)
            b=p.arg(d.node,'body')
            if len(b.text)>5600:
                continue
            try:
                calls=[*guarded_alternatives(b,env),*induction.guarded_calls(b,env)]
            except ValueError:
                calls=[]
            for name,args,method,guards in calls:
                if name.split('::')[-1]==d.name and len(args)==len(d.params):
                    changes=[(k,new) for k,new in zip(d.params,args) if env[k]!=new]
                    if len(changes)!=1:
                        continue
                    for k,new in changes:
                        old=env[k]
                        if old in t.params and old!=new and old in sr.words(new) and len(new)<150:
                            transitions.append((old,new,' && '.join('('+v+')' for v in guards)))
            if depth<4:
                children=[v for v in b.named_children if v.type not in sr.COMMENTS]
                if len(children)!=1:
                    continue
                try:
                    raw=app.subst(children[0],env)
                except ValueError:
                    continue
                rn=fs.node(raw)
                if rn is None:
                    continue
                if len(raw)<=260:
                    rules.append(raw)
                for v in induction.conjuncts(rn):
                    if v.type=='quantifier_expression' and len(v.text)<350:
                        rules.append(fs.text(v))
                    if len(v.text)<900:
                        work.append((d,v,depth+1))
    return transitions,j.unique(rules)


@dataclass(frozen=True)
class Move:
    var:str
    value:str
    measure:str
    guard:str
    explicit:bool


def metric(d,k):
    raw=d.params[k]
    if raw in app.NUM:
        return k
    if raw.startswith('Seq<'):
        return k+'.len()'
    return ''


def moves(cat,t,posts,transitions):
    found=[]
    words=identifier_stream(posts)
    known={}
    g=induction.build(cat,t)
    for step in (g or {}).get('groups',()):
        known[step.parameter,step.previous]=step.guard
    for k,new,guard in transitions:
        if guard or (k,new) not in known:
            known[k,new]=guard or known.get((k,new),'')
    for (k,new),guard in known.items():
        if k not in t.params or k not in words:
            continue
        measure=metric(t,k) or k
        if not guard and not metric(t,k):
            continue
        found.append(Move(k,new,measure,guard,True))
    for pre in clauses(t,'requires'):
        for n in induction.conjuncts(pre):
            sides=p.binary(n,'<=') or p.binary(n,'<')
            if not sides:
                continue
            low,high=map(fs.text,sides)
            if t.params.get(low) not in app.NUM or t.params.get(high) not in app.NUM:
                continue
            distance='('+high+' as int) - ('+low+' as int)'
            for k,change in [(high,'- 1'),(low,'+ 1')]:
                if k in words:
                    found.append(Move(k,'(('+k+' '+change+') as '+t.params[k]+')',distance,low+' < '+high,True))
    for k,ty in t.params.items():
        if k not in words or not metric(t,k):
            continue
        if ty.startswith('Seq<'):
            value=k+'.drop_last()'
        else:
            value='(('+k+' - 1) as '+ty+')' if ty!='int' else '('+k+' - 1)'
        found.append(Move(k,value,metric(t,k),metric(t,k)+' > 0',False))
    return j.unique(found)


def projections(cat,t,post,k):
    for x in j.subterms(post):
        if k not in sr.words(fs.text(x)) or x.type not in ('call_expression','index_expression','field_expression'):
            continue
        if x.type=='call_expression' and (d:=definition(cat,t,x)):
            decl,args=d
            b=p.arg(decl.node,'body')
            children=[c for c in b.named_children if c.type not in sr.COMMENTS]
            raw=''
            if len(children)==1 and len(children[0].text)<=480:
                try:
                    raw=app.subst(children[0],args)
                except ValueError:
                    pass
            yield fs.text(x),decl.result,raw
        else:
            yield fs.text(x),'',''


def build(cat,t):
    if not t or t.mode!='proof' or t.result or p.arg(t.node,'body') is None or 'external_body' in p.header(t):
        return None
    cat=cat if isinstance(cat,j.visible_transport.Catalog) else j.visible_transport.Catalog(cat)
    posts=clauses(t,'ensures')
    pre=clauses(t,'requires')
    if not posts or not (set(t.params)&identifier_stream(posts)) or any(len(n.text)>2200 for n in posts):
        return None
    transitions,hints=fragments(cat,t,[*posts,*pre])
    candidates=moves(cat,t,posts,transitions)
    frames=[]
    for move in candidates:
        k=move.var
        for goal in posts:
            if k not in sr.words(fs.text(goal)):
                continue
            for cur,ty,definition_text in projections(cat,t,goal,k):
                n=fs.node(cur)
                if n is None:
                    continue
                try:
                    nxt=app.subst(n,{k:move.value})
                    pre2=[app.subst(v,{k:move.value}) for v in pre if k in sr.words(fs.text(v))]
                except ValueError:
                    continue
                guard=[s for s in [move.guard,*pre2] if s]
                if not guard or any(len(a)>540 for a in guard):
                    continue
                if move.measure==k and t.params[k] in app.NUM and not move.guard:
                    guard.append('0 <= '+move.value+' && '+move.value+' < '+k)
                cond=' && '.join('('+s+')' for s in j.unique(guard))
                current=fs.text(goal)
                if len(current)>380 or len(nxt)>220 or len(cond)>720:
                    continue
                context=sr.words(cur+' '+current)
                useful=sorted([v for v in hints if v!=definition_text],key=lambda v:(-len(sr.words(v)&context),len(v)))
                data=dict(move=move,cur=cur,nxt=nxt,ty=ty,definition=definition_text,
                          hints=useful[:2],goal=current,cond=cond)
                count=sum(cur in fs.text(v) for v in posts)
                score=(move.explicit,int(ty.startswith(('Set<','Seq<','Map<'))),count,
                       int(bool(ty) and ty!='bool'),-len(pre2),-len(cond),-len(cur),-list(t.params).index(k))
                frames.append((score,data))
    frames.sort(key=lambda v:v[0],reverse=True)
    if not frames:
        return None
    f=frames[0][1]
    if any(name in t.params for name in ('now','prior')):
        return None
    goals=[f['goal'],*(fs.text(v) for v in posts if f['cur'] in fs.text(v) and len(v.text)<170)]
    lines=['Give a relation between two observations in the induction step, and a boundary fact in the else branch. Return JSON {"links":[{"step":"expression","base":"expression"}]}, at most two alternatives. Use now and prior (step only); empty strings leave an arm to the prover.',
           'Goal: '+' AND '.join(j.unique(goals)[:2]),'now = '+f['cur'],'prior = '+f['nxt'],'Step when '+f['cond']]
    if f['ty']:
        lines.append('Observation type: '+f['ty'])
    if f['definition'] and len(f['definition'])<=260:
        lines.append('now unfolds to '+f['definition'])
    for fact in sorted(map(fs.text,pre),key=lambda s:(f['move'].var not in sr.words(s),len(s))):
        if len(fact)<=140 and len('\n'.join(lines))+len(fact)<890:
            lines.append('Given: '+fact)
    for h in f['hints']:
        if len('\n'.join(lines))+len(h)<=1160:
            lines.append('Local law: '+h)
    prompt='\n'.join(lines)
    if len(prompt)>1250:
        return None
    return dict(frame=f,frames=[v for _,v in frames],prompt=prompt,cat=cat,target=t)


def allowed(s,v,base):
    if not v:
        return ''
    x=j.safe.expr(v)
    vocab=sr.words(s['prompt'])|set(s['target'].params)|{'as','nat','int','true','false','now','prior'}
    ty=s['frame']['ty'].split('<')[0]
    if ty in ('Set','Map','Seq'):
        vocab.update({'Set','Map','Seq','empty','insert','remove','push','subrange','len','last','drop_last','contains','dom','index','finite'})
    if not x or len(x)>225 or sr.words(x)-vocab or (base and 'prior' in sr.words(x)):
        return None
    return x


def decode(s,raw):
    opts=[]
    if not isinstance(raw,dict) or not isinstance(raw.get('links'),list):
        return opts
    for r in raw['links'][:2]:
        if not isinstance(r,dict):
            continue
        pair=[allowed(s,r.get(k,''),k=='base') for k in ('step','base')]
        if None not in pair and any(pair):
            opts.append(tuple(pair))
    return j.unique(opts)


def defaults(f):
    links=[('','')]
    if f['ty'].startswith('Set<'):
        for x in (f['move'].var,f['move'].value):
            links.append(('(now =~= prior.insert('+x+')) && !prior.contains('+x+')','now =~= Set::empty()'))
    elif f['ty'].startswith('Seq<'):
        links.append(('now.drop_last() =~= prior','now =~= Seq::empty()'))
    elif f['ty'] in app.NUM:
        links.extend([('now == prior + 1',''),('now == prior','')])
    else:
        links.append(('now == prior',''))
    return links


def compile_link(s,f,link,assist):
    t=s['target']
    move=f['move']
    args={k:(move.value if k==move.var else k) for k in t.params}
    name=('Self::' if t.kind and 'self' not in t.params else '')+t.name
    generic=p.arg(t.node,'type_parameters')
    if generic is not None and t.generics and all(c.type in ('type_parameter','line_comment','block_comment') for c in generic.named_children):
        name+='::<'+', '.join(t.generics)+'>'
    call=induction.branch.call_text(name,t.params,args)
    sides=[]
    for raw,is_base in zip(link,(False,True)):
        lines=[]
        if raw:
            n=fs.node(raw)
            if n is None:
                return None
            try:
                actual=app.subst(n,{'now':f['cur'],'prior':f['nxt']})
            except ValueError:
                return None
            if assist:
                cache=s.setdefault('support_cache',{})
                if actual not in cache:
                    if 'index' not in s:
                        s['index']=j.Index(s['cat'],t,render=app.subst)
                    givens=[fs.text(v) for v in clauses(t,'requires')]
                    cache[actual]=next((a.call for a in s['index'].match(actual,givens,t.params)
                        if j.normalized(a.fact)==j.normalized(actual)),None)
                if cache[actual]:
                    lines.append(cache[actual])
            lines.append('assert(('+actual+'));')
        sides.append('\n'.join(lines))
    dec='' if clauses(t,'decreases') else 'decreases '+move.measure+',\n'
    return dec+'{\nif '+f['cond']+' {\n'+call+'\n'+sides[0]+'\n} else {\n'+sides[1]+'\n}\n}'


def plans(s,proposed):
    f=s['frame']
    ordered=[(f,l) for l in proposed]
    unique=[]
    for g in s['frames']:
        if g['move'] not in [v['move'] for v in unique]:
            unique.append(g)
    ordered.extend((g,('','')) for g in unique[:3])
    ordered.extend((f,l) for l in defaults(f))
    seen=set()
    for assist in (True,False):
        for g,link in ordered:
            b=compile_link(s,g,link,assist)
            if b and b not in seen:
                seen.add(b)
                yield dict(body=b,step=link[0],base=link[1],pivot=g['move'].var)
                if len(seen)>=6:
                    return
