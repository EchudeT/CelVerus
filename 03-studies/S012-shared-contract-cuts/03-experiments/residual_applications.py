"""Residualize ordinary lemma applications against a goal; complete related slots together."""
from collections import defaultdict
from dataclasses import dataclass
from itertools import product
import re

import relation_splice as join
from observer_laws import compatible
from witness_splice import replace_without_capture as subst

p,fs,sr=join.p,join.fs,join.sr
clauses=join.clauses
NUM={'int','nat','u8','u16','u32','u64','usize','i32','i64'}
LOGIC={'==','===','=~=','<==>','<','<=','>','>=','!=','+','-','*','/','%','&&','||','==>'}


def formulas(raw):
    """One transparent head expansion helps match an abstract post to its caller's goal."""
    n=fs.node(raw)
    return list(join.ct.induction.conjuncts(n)) if n is not None else []


def views(n,focus):
    yield n
    if p.unwrap(n).type=='call_expression' and len(n.text)<500:
        reduced=focus.reduce(fs.text(n),fuel=3)
        if reduced is not None and reduced!=n and len(reduced.text)<900:
            yield from join.ct.induction.conjuncts(reduced)


@dataclass
class Rule:
    decl:object
    path:str
    types:dict
    fact:object
    pre:tuple
    guards:tuple


@dataclass
class Frame:
    rule:Rule
    fixed:dict
    holes:tuple
    goal:str
    given:tuple
    scope:dict
    bind:dict
    guards:tuple
    score:tuple


def laws(cat,target,given,*,size=len,post_limit=1800):
    for d in cat.rules:
        if d.library or d is target or d.result or len(d.params)>8:
            continue
        path=cat.call_owner(d,target)
        if not path:
            continue
        for post in clauses(d,'ensures'):
            if size(post.text)>post_limit:
                continue
            for bound,guards,atom in join.split(post):
                if not (bound.keys() & d.params.keys()):
                    yield Rule(d,path,{**d.params,**bound},atom,tuple(clauses(d,'requires')),guards)
    for h in given:
        n=fs.node(h)
        if n is not None:
            for bound,guards,atom in join.split(n):
                if bound:
                    yield Rule(None,'',bound,atom,(),guards)


def subs(n,variables=()):
    return [(join.form(x,variables),x) for x in join.subterms(n)]


def type_ok(expected, term, scope, decl):
    if term not in scope or not expected or not scope[term]:
        return True
    actual=scope[term]
    return expected==actual or (decl is not None and (expected in decl.generics or compatible(expected,actual,decl)))


def mark_rules(cat,target,scopes,inputs):
    # Index the local side once. Store actual text, since the term abstraction omits parentheses.
    for bind,guards,goal_node in scopes:
        goal=fs.text(goal_node)
        if len(goal)>680 or bind.keys() & target.params.keys():
            continue
        scope={**target.params,**bind}
        given=tuple(dict.fromkeys([*map(fs.text,guards),*inputs]))
        focus=fs.Focus(cat,target)
        heads=defaultdict(list)
        terms={}
        focus_goal=join.form(goal_node)
        for primary,raw in [(True,goal),*((False,x) for x in given if len(x)<=750)]:
            for n in formulas(raw):
                for root in views(n,focus):
                    for form,node in subs(root):
                        text=fs.text(node)
                        terms[form]=text
                        if len(text)<=460 and (len(form)>1 or form[0].startswith('call:')):
                            heads[form[0]].append((form,primary,form==focus_goal))
        for rule in laws(cat,target,given):
            formals=rule.types
            for post,root in [(True,rule.fact),*((False,v) for v in (*rule.pre,*rule.guards) if len(v.text)<700)]:
                for variant in views(root,focus) if post else (root,):
                    for pat,node in subs(variant,formals):
                        if pat[0] not in heads or not (len(pat)>1 or pat[0].startswith('call:')):
                            continue
                        for actual,primary,whole in heads[pat[0]]:
                            exact=post and whole and node==variant
                            if pat[0] in LOGIC and not exact:
                                continue
                            m={}
                            if not join.ct.w.unify(pat,actual,m) or any(v not in terms for v in m.values()):
                                continue
                            fixed={k:terms[v] for k,v in m.items()}
                            if any(not type_ok(formals[k],v,scope,rule.decl) for k,v in fixed.items()):
                                continue
                            used=(set(rule.decl.params) if rule.decl else set()) | (set(formals) &
                                sr.words(' '.join(fs.text(x) for x in (rule.fact,*rule.guards,*rule.pre))))
                            holes=tuple(k for k in formals if k in used and k not in fixed)
                            if len(holes)>3 or (not holes and not exact):
                                continue
                            specificity=sum(1 for v in join.ct.w.walkterm(pat) if not v[0].startswith('$'))
                            if not exact and not fixed:
                                continue
                            score=(int(exact),int(primary and post),min(12,specificity),
                                   int(post),len(fixed),-len(holes),-len(rule.pre)-len(rule.guards))
                            yield Frame(rule,fixed,holes,goal,given,scope,bind,tuple(map(fs.text,guards)),score)


def render(frame,args):
    r=frame.rule
    call=''
    if r.decl:
        call=join.ct.induction.branch.call_text(r.decl.name if 'self' in r.decl.params else r.path,r.decl.params,args)
    return call,subst(r.fact,args),[subst(x,args) for x in (*r.pre,*r.guards)]


def body(frame,lines):
    inner='\n'.join(x for x in lines if x)
    guard=' && '.join('('+s+')' for s in frame.guards)
    if frame.bind:
        inner=sr.introduced(sr.Quant(frame.bind,guard,frame.goal,()),inner)
    elif guard:
        inner='if '+guard+' {\n'+inner+'\n}'
    return '{\n'+inner+'\n}'


def key(f):
    return (f.rule.path,fs.text(f.rule.fact),tuple(sorted(f.fixed.items())),f.holes,f.goal,tuple(f.bind.items()),f.guards)


def abstract(f):
    occupied=set(f.scope) | sr.words(' '.join(f.given+(f.goal,)))
    prefix='slot'
    while any(prefix+str(i) in occupied for i in range(len(f.holes))):
        prefix+='_'
    names=[prefix+str(i) for i in range(len(f.holes))]
    _,fact,needs=render(f,{**f.fixed,**dict(zip(f.holes,names))})
    used=set(names)
    obstacles=[x for x in needs if sr.words(x)&used]
    obstacles.sort(key=lambda x:(-len(sr.words(x)&used),len(x)))
    shown=[fact,*obstacles[:2]]
    if any(len(x)>340 for x in shown):
        return None
    goals=sorted(f.given,key=lambda x:(-len(sr.words(x)&sr.words(' '.join(shown+[f.goal]))),len(x)))
    given=[g for g in goals if len(g)<=220][:2]
    sig=', '.join(n+': '+(f.rule.types[k] or 'inferred') for n,k in zip(names,f.holes))
    content=[f.goal,fact,*obstacles[:2],*given]
    visible=sr.words(' '.join(content))
    locals_=', '.join(k+': '+ty for k,ty in f.scope.items() if k in visible or ty in [f.rule.types[h] for h in f.holes])
    q='\n'.join(['Fill the slots jointly to use this proof rule. Return JSON {"rows":[["term", "..."]]}, one column per slot, at most two rows. Use "*" for a column the engine should enumerate.',
                 'Slots (in order): '+sig,'Need: '+f.goal,'Rule yields: '+fact,
                 *('Rule condition: '+s for s in obstacles[:2]),*('Given: '+s for s in given),'Locals: '+locals_])
    return (q,sr.words(' '.join(content+[locals_]))) if len(q)<=1250 else None


def pool(f,h):
    ty=f.rule.types[h]
    hints=[]
    for s in (f.goal,*f.given):
        n=fs.node(s)
        if n is None:
            continue
        for _,node in subs(n):
            x=fs.text(node)
            if len(x)<=100 and (node.type in ('integer_literal','field_expression','type_cast_expression','index_expression')
                                 or (node.type=='binary_expression' and join.form(node)[0] in ('+','-','*','/','%'))):
                hints.append(x)
    locals_=[v for v in f.scope if type_ok(ty,v,f.scope,f.rule.decl)]
    hints=[v for v in hints if ty in NUM or not re.match(r'^\d',v)]
    base=join.unique([*sorted(locals_,key=lambda v:(v!=h,v not in sr.words(f.goal),len(v))),*hints])
    if ty in NUM:
        base=join.unique([*base,'0','1',*(v+' + 1' for v in hints[:4])])
    return base[:12]


def plans_for(f):
    domains=[pool(f,h) for h in f.holes]
    if any(not v for v in domains):
        return [],domains
    # Score concrete guard constraints as well as identifiers and tuple diversity.
    known={join.normalized(s) for s in f.given}
    ranked=[]
    for values in product(*(d[:8] for d in domains)):
        args={**f.fixed,**dict(zip(f.holes,values))}
        try:
            _,fact,needs=render(f,args)
        except ValueError:
            continue
        matches=sum(join.normalized(n) in known for n in needs)
        cost=sum(d.index(v) for d,v in zip(domains,values))
        ranked.append(((-matches,-int(join.normalized(fact)==join.normalized(f.goal)),cost,
                         -len(set(values)),sum(map(len,values)),values),values))
    intervals=[]
    def span(n):
        outer=join.form(n) if n is not None else ()
        if len(outer)!=3 or outer[0] not in ('<','<='):
            return None
        inner=outer[1]
        if len(inner)==3 and inner[0] in ('<','<='):
            left=p.unwrap(p.arg(n,'left'))
            return (fs.text(p.arg(left,'left')),inner[0],inner[2],outer[0],fs.text(p.arg(n,'right')))
    for guard in f.rule.guards:
        partial=span(fs.node(subst(guard,f.fixed)))
        if not partial or set(f.holes)!={partial[0],partial[4]}:
            continue
        for given in f.given:
            bound=span(fs.node(given))
            if bound and partial[2]==bound[2]:
                lo,hi=bound[0],bound[4]
                if partial[1]=='<' and bound[1]=='<=':
                    lo='('+lo+') - 1'
                if partial[3]=='<' and bound[3]=='<=':
                    hi='('+hi+') + 1'
                mapping={partial[0]:lo,partial[4]:hi}
                intervals.append(tuple(mapping[k] for k in f.holes))
    return join.unique(intervals+[v for _,v in sorted(ranked)])[:4],domains


def build(cat,target):
    if not target or target.mode!='proof' or target.result:
        return None
    cat=cat if isinstance(cat,join.visible_transport.Catalog) else join.visible_transport.Catalog(cat)
    scopes=[q for post in clauses(target,'ensures') if len(post.text)<=2200 for q in join.split(post)]
    givens=[fs.text(n) for pre in clauses(target,'requires') for n in join.ct.induction.conjuncts(pre)]
    frames={}
    for f in mark_rules(cat,target,scopes,givens):
        k=key(f)
        if k not in frames or f.score>frames[k].score:
            frames[k]=f
    ranked=sorted(frames.values(),key=lambda f:(tuple(-v for v in f.score),len(f.rule.fact.text),str(key(f))))
    direct=[]
    chosen=None
    for f in ranked:
        try:
            if not f.holes:
                call,fact,needs=render(f,f.fixed)
                lines=[call,'assert(('+fact+'));']
                if call or needs:
                    b=body(f,lines)
                    if b not in direct and len(direct)<2:
                        direct.append(b)
            elif chosen is None and (card:=abstract(f)):
                chosen=(f,*card)
        except ValueError:
            continue
        if chosen and len(direct)==2:
            break
    if not chosen:
        return dict(direct=direct,frame=None) if direct else None
    f,prompt,vocab=chosen
    defaults,domains=plans_for(f)
    return dict(frame=f,prompt=prompt,vocab=vocab,direct=direct,defaults=defaults,domains=domains,
                cat=cat,target=target,count=sum(bool(x.holes) for x in frames.values()))


def decode(s,answer):
    if not isinstance(answer,dict) or not isinstance(answer.get('rows'),list):
        return []
    rows=[]
    for row in answer['rows'][:2]:
        if not isinstance(row,list) or len(row)!=len(s['domains']):
            continue
        cols=[]
        for x,domain in zip(row,s['domains']):
            if x=='*':
                cols.append(domain[:2])
            elif (x:=join.safe.expr(x)) and len(x)<=150 and sr.words(x)<=s['vocab']|{'as','nat','int','true','false'}:
                cols.append([x])
            else:
                break
        if len(cols)==len(row):
            rows.extend(product(*cols))
    return join.unique(rows)[:4]


def candidates(s,rows):
    if not rows:
        return
    f=s['frame']
    index=join.Index(s['cat'],s['target'],render=subst)
    available={join.normalized(v) for v in f.given}
    groups=[]
    for row in rows:
        values={**f.fixed,**dict(zip(f.holes,row))}
        try:
            call,fact,needs=render(f,values)
        except ValueError:
            continue
        support=[]
        for need in needs[:4]:
            if join.normalized(need) in available:
                continue
            match=next((a for a in index.match(need,f.given,f.scope) if a.call!=call and
                        join.normalized(a.fact)==join.normalized(need)),None)
            if match:
                support.append(match.call)
            if not (sr.words(need)&f.scope.keys()) and fs.node(need) is not None:
                support.append('assert(('+need+')) by (compute);')
        brief=body(f,[call,'assert(('+fact+'));'])
        full=body(f,[*join.unique(support),call,*('assert(('+x+'));' for x in needs),'assert(('+fact+'));'])
        groups.append([(brief,row),(full,row)])
    seen=set()
    for batch in zip(*groups):
        for b,row in batch:
            if b not in seen:
                seen.add(b)
                yield dict(body=b,row=row)
