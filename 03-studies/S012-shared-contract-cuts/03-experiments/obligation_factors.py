"""Factor a function contract into closed sequents and compile scoped proof plans."""
from collections import Counter
from functools import lru_cache
import re

import focused_search as focused
import focused_specs as fs
import scoped_relations as sr
import scoped_triggers as triggers
from local_cut_search import expr
from observer_helpers import conjunction
from observer_laws import std_path
from system_contracts import clauses

p=fs.p
STOP=set('forall exists self int nat true false implies usize contains len from as spec fn vstd'.split())


def clean(s):
    return re.sub(r'#\s*\[\s*(?:trigger|auto)\s*\]\s*','',triggers.prefix_attributes(s)[1]).strip()


def types_in(ty):
    return set(re.findall(r'[A-Za-z_]\w*',ty))


def words(s):
    return set(re.findall(r'[a-z]+|[A-Z][a-z]+',s.lower()))-STOP


@lru_cache(maxsize=8192)
def signature(d):
    pre=[fs.text(x) for x in clauses(d,'requires')]
    post=[fs.text(x) for x in clauses(d,'ensures')]
    return pre,post,words(' '.join(post)),words(d.name)


def context(cat,t,fac,requirements):
    focus=fac['goal']+' '+' '.join(fac['guards'])
    terms=words(focus);given=words(' '.join(requirements))
    types=set().union(*(types_in(v) for v in {**t.params,**fac['bind']}.values())) if t.params or fac['bind'] else set()
    ranked=[]
    specs=[]
    for d in cat.decls:
        if d is t:
            continue
        if d.mode=='spec' and not d.library and d.name in sr.words(focus+' '+' '.join(requirements)):
            body=p.arg(d.node,'body')
            if body and (d.module==t.module or (d.public and b'open' in d.node.text[:body.start_byte-d.node.start_byte])):
                defs=fs.text(body)
                if len(defs)<=650:
                    specs.append((int(d.name in sr.words(fac['goal'])),d.name,d.params,defs))
        if d.mode!='proof' or d.result or len(d.params)>8:
            continue
        path=std_path(cat,d) if d.library else cat.call_owner(d,t)
        if not path:
            continue
        pre,post,symbols,lex=signature(d)
        if not post:
            continue
        overlap=len(terms&symbols); names=len(terms&lex)
        typed=len(types & types_in(' '.join(d.params.values())+' '+d.owner))
        if not (overlap or names) or (d.library and not typed and not names):
            continue
        rank=2.5*names+2*overlap+min(typed,4)+.3*len(given&symbols)+4*(not d.library)-.2*len(pre)
        ranked.append((rank,d.key,path,d,pre,post))
    ranked.sort(key=lambda x:(-x[0],len(x[1]),x[1]))
    unique={}
    for _,_,path,d,pre,post in ranked:
        if d.name not in unique:
            unique[d.name]=dict(name=d.name,path=path,params=d.params,requires=pre,ensures=post)
        if len(unique)==12:
            break
    ds=[name+'('+', '.join(par)+') = '+body for _,name,par,body in sorted(specs,key=lambda x:(-x[0],len(x[3]),x[1]))[:3]]
    return list(unique.values()),ds


def pieces(focus,expr_text,bind,guards,out,depth=0):
    goal=clean(expr_text)
    if not goal or len(out)>=10 or len(goal)>4100:
        return
    n=fs.node(goal)
    norm=focus.reduce(goal) if n is not None else None
    if depth<8 and norm is not None:
        if norm.type=='quantifier_expression' and norm.text.lstrip().startswith(b'forall'):
            formal=next((c for c in norm.named_children if c.type=='closure_parameters'),None)
            old=sr.parameters(formal) if formal is not None else {}
            if old and len(bind)+len(old)<=5:
                env={k:focus.fresh() for k in old}
                inner=sr.render(p.arg(norm,'body'),env)
                pieces(focus,inner,{**bind,**{env[k]:v for k,v in old.items()}},guards,out,depth+1)
                return
        both=p.binary(norm,'&&')
        if both or norm.type=='big_and_expression':
            for c in both or norm.named_children:
                if c.type not in sr.COMMENTS:
                    pieces(focus,fs.text(c),bind,guards,out,depth+1)
            return
        imp=p.binary(norm,'==>')
        if imp:
            pieces(focus,fs.text(imp[1]),bind,[*guards,clean(fs.text(imp[0]))],out,depth+1)
            return
        eq=p.binary(norm,'<==>')
        if not eq:
            boolean=p.binary(norm,'==')
            if boolean and any(p.unwrap(c).type=='quantifier_expression' for c in boolean):
                eq=boolean
        if eq:
            a,b=map(fs.text,eq)
            pieces(focus,b,bind,[*guards,clean(a)],out,depth+1)
            pieces(focus,a,bind,[*guards,clean(b)],out,depth+1)
            return
    used=sr.words(goal+' '+' '.join(guards))
    out.append(dict(bind={k:v for k,v in bind.items() if k in used},guards=guards,goal=goal))


def trigger(fac):
    if not fac['bind']:
        return ''
    cov=triggers.trigger_covers(dict(bind=fac['bind'],body=conjunction(fac['guards'])+' ==> ('+fac['goal']+')'))
    return '#![trigger '+', '.join(cov[0])+'] ' if cov else ''


def wrap(fac,body=None):
    goal='('+fac['goal']+')'
    guard=conjunction(fac['guards']) if fac['guards'] else ''
    params=', '.join(k+(': '+ty if ty else '') for k,ty in fac['bind'].items())
    if params:
        head='forall |'+params+'| '+fac.get('trigger','')
        if body is None:
            return head+(guard+' ==> ' if guard else '')+goal
        return 'assert '+head+(guard+' implies ' if guard else '')+goal+' by {\n'+body+'\n}'
    if body is None:
        return '('+guard+') ==> '+goal if guard else goal
    code='assert('+goal+') by {\n'+body+'\n}'
    return 'if '+guard+' {\n'+code+'\n}' if guard else code


def build(cat,t,masked=False):
    if not t or t.mode not in ('exec','proof') or (masked and t.mode=='exec'):
        return None
    region=p.arg(t.node,'body')
    ens=next((n for n in p.rep.walk(t.node) if n.type=='ensures_clause'),None)
    if ens is None or region is None or ens.start_byte>region.start_byte:
        return None
    pre=[fs.text(n) for n in clauses(t,'requires')]
    post=[fs.text(n) for n in clauses(t,'ensures')]
    if not post:
        return None
    focus=fs.Focus(cat,t)
    focus.used.update(sr.words(' '.join(pre+post)))
    factors=[]
    ret=p.arg(t.node,'return_type')
    witness=None
    if t.result and t.mode=='proof':
        if ret is None or ret.type!='named_return_type' or len(ret.named_children)!=2:
            return None
        v,ty=map(fs.text,ret.named_children)
        formula=conjunction([clean(x) for x in post])
        witness='choose |'+v+': '+ty+'| '+formula
        factors.append(dict(bind={},guards=[],goal='exists |'+v+': '+ty+'| '+formula))
    else:
        for q in post:
            pieces(focus,q,{},[],factors)
    if not factors:
        return None
    tail=p.txt(region)
    exits=[]
    if t.mode=='exec':
        rv=fs.text(ret.named_children[0]) if ret is not None and ret.type=='named_return_type' else None
        for n in p.rep.walk(region):
            if n.type=='return_expression':
                parent=n.parent
                if parent.type=='expression_statement' and parent.parent and parent.parent.type=='block':
                    exits.append([parent.start_byte-region.start_byte,fs.text(n.named_children[0]) if n.named_children else ''])
        children=[c for c in region.named_children if c.type not in sr.COMMENTS]
        if children and children[-1].type not in ('expression_statement','let_declaration','if_expression','for_expression','while_expression'):
            exits.append([children[-1].start_byte-region.start_byte,fs.text(children[-1])])
        if not exits:
            if rv:
                return None
            exits.append([len(region.text)-1,''])
    else:
        rv=None
    unique={wrap(f):f for f in factors}
    axes=[]
    for k,ty in t.params.items():
        if ty.startswith('Seq<'):
            axes.append(dict(var=k,ty=ty,next=k+'.drop_last()',rank=k+'.len()',test=k+'.len() > 0',
                             fact=k+' =~= '+k+'.drop_last().push('+k+'.last())'))
        if ty.startswith('Set<'):
            axes.append(dict(var=k,ty=ty,next=k+'.remove('+k+'.choose())',rank=k+'.len()',test=k+'.finite() && !'+k+'.is_empty()',fact=k+'.contains('+k+'.choose())'))
        if ty in ('nat','int','usize','u64'):
            axes.append(dict(var=k,ty=ty,next='(('+k+'-1) as '+ty+')',rank=k,test=k+' > 0',fact=''))
    for f in unique.values():
        f['trigger']=trigger(f)
        f['calls'],f['defs']=context(cat,t,f,pre)
        f['axes']=axes[:4] if t.mode=='proof' and not t.result else []
    sig=p.arg(t.node,'parameters');gen=p.arg(t.node,'type_parameters')
    return dict(factors=list(unique.values()),pre=pre,params=t.params,region=[region.start_byte,region.end_byte],
                ensures=[ens.start_byte,ens.end_byte],mode=t.mode,base='{}' if masked else tail,returns=rv,
                witness=witness,exits=exits,signature=fs.text(sig),generic=fs.text(gen) if gen else '',
                associated=bool(t.kind),method='self' in t.params,where=bool(p.arg(t.node,'where_clause')))


def question(space,fac):
    local={**space['params'],**fac['bind']}
    lines=['One closed Verus subgoal; the program proves other obligations separately. Enumerate TWO different short derivations. JSON {"plans":[{"U":[[0,["arg"]]],"F":[{"f":"Boolean expression","v":"optional type for fresh u","g":"optional guard"}],"S":"case predicate","A":null}]}. U calls a listed lemma (include receiver); F supplies up to 3 intermediate facts, each can bind u; S and induction axis A are optional. Use Verus expressions only. Empty fields may be omitted.',
           'Variables '+', '.join(k+':'+v for k,v in local.items()),'Goal '+fac['goal']]
    for h in fac['guards'][-3:]:
        if len(h)<=470:
            lines.append('Assume '+h)
    for q in sorted(space['pre'],key=lambda x:(-len(words(x)&words(fac['goal'])),len(x)))[:4]:
        if len(q)<400:
            lines.append('Given '+q)
    for i,a in enumerate(fac['axes']):
        lines.append('A'+str(i)+' induction on '+a['var']+' via '+a['next'])
    for d in fac['defs'][:2]:
        if len(d)<430:
            lines.append('Def '+d)
    for i,c in enumerate(fac['calls'][:7]):
        line='L'+str(i)+' '+c['name']+'('+', '.join(k+':'+v for k,v in c['params'].items())+')'
        post=min(c['ensures'],key=len)
        if len(line)+len(post)<=270:
            line+=' gives '+post
        if sum(map(len,lines))+len(line)>3050:
            break
        lines.append(line)
    q='\n'.join(lines)
    return q if len(q)<=3200 else None


def decode(space,fac,q,reply):
    if not isinstance(reply,dict) or not isinstance(reply.get('plans'),list):
        return []
    allowed=set(re.findall(r'^L(\d+) ',q,re.M))
    types=set(space['params'].values())|set(fac['bind'].values())|{'int','nat','usize','bool'}
    for ty in list(types):
        types.update(re.findall(r'\b[A-Z]\w*\b',ty))
    result=[]
    for r in reply['plans'][:2]:
        if not isinstance(r,dict):
            continue
        calls=[]
        for pair in (r.get('U') or [])[:3] if isinstance(r.get('U'),list) else []:
            if not isinstance(pair,list) or len(pair)!=2:
                continue
            idx=focused.joins.number(pair[0],'L',len(fac['calls']))
            if idx is None or str(idx) not in allowed:
                continue
            d=fac['calls'][idx];args=pair[1]
            if not isinstance(args,list) or len(args)!=len(d['params']) or not all(expr(x) for x in args):
                continue
            call=(('('+args[0]+').'+d['name']+'('+', '.join(args[1:])+');') if 'self' in d['params']
                  else d['path']+'('+', '.join(args)+');')
            calls.append(call)
        facts=[]
        for x in (r.get('F') or [])[:3] if isinstance(r.get('F'),list) else []:
            if isinstance(x,str):
                x=dict(f=x)
            if not isinstance(x,dict) or not expr(x.get('f')):
                continue
            ty=x.get('v') or ''
            if not isinstance(ty,str) or (ty and (ty not in types or 'u' in {**space['params'],**fac['bind']})):
                continue
            guard=expr(x.get('g')) or ''
            child=dict(bind={'u':ty} if ty else {},guards=[guard] if guard else [],goal=x['f'])
            child['trigger']=trigger(child)
            facts.append(child)
        split=expr(r.get('S'))
        axis=focused.joins.number(r.get('A'),'A',len(fac['axes']))
        if calls or facts or split or axis is not None:
            result.append(dict(calls=calls,facts=facts,split=split,axis=axis))
    return result


def restore(space,statements,helpers=''):
    if space['mode']=='proof':
        tail=space['witness'] or ''
        return '{\n'+statements+'\n'+tail+'\n}\n'+helpers
    body=space['base'].encode()
    for pos,ret in sorted(space['exits'],reverse=True):
        local=statements
        if space['returns'] and ret:
            local=sr.substitute(local,{space['returns']:'('+ret+')'})
        body=body[:pos]+('proof {\n'+local+'\n}\n').encode()+body[pos:]
    return body.decode()


def source(raw,space,body,factor=None):
    lo,hi=space['region']
    modified=raw[:lo]+body.encode()+raw[hi:]
    if factor is not None:
        a,b=space['ensures']
        modified=modified[:a]+('ensures '+wrap(factor)+',\n').encode()+modified[b:]
    return modified.decode()
