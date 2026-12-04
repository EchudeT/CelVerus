"""Join partial substitutions from concrete goal subterms; expose only locally actionable proof moves."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, islice, product
import re

import observer_helpers as helper
from observer_laws import compatible, std_path
import path_induction as p
from scoped_relations import IDENT, Quant, introduced, positive_scopes, render, substitute
from system_contracts import clauses, clean
import witness_index as w

BIN = {'==','===','=~=','<==>','==>','&&','||','+','-','*','/','%','<','>','<=','>=','!=','<<','>>','&','|'}
FLIP = {'eq','<==>'}
AMBIENT = {'eq','!=','&&','||','==>','<==>','<','<=','>','>='}


def tree(n, variables):
    n=p.unwrap(n)
    if n.type=='call_expression':
        name,args=helper.applied(n)
        return ('apply' if name in variables else 'call:'+name,
                *((('$'+name,),) if name in variables else ()),*(tree(a,variables) for a in args))
    if n.type=='binary_expression':
        op=w.flat(p.arg(n,'operator'))
        if op in BIN:
            return ('eq' if op in ('==','===','=~=') else op,
                    tree(p.arg(n,'left'),variables),tree(p.arg(n,'right'),variables))
    if n.type=='index_expression' and len(n.named_children)==2:
        return ('index',*(tree(c,variables) for c in n.named_children))
    if n.type=='field_expression':
        return ('field:'+w.flat(p.arg(n,'field')),tree(p.arg(n,'value'),variables))
    if n.type=='unary_expression':
        return (n.children[0].type,tree(n.named_children[-1],variables))
    label=clean(p.txt(n))
    return (('$' if label in variables else '')+label,)


def pieces(node,variables):
    """Binders are atomic unless the caller explicitly opens them first."""
    form=tree(node,variables)
    sizes={}
    def visit(t):
        size=1+sum(visit(c) for c in t[1:])
        if size>1:
            sizes[t]=size
        return size
    visit(form)
    return sizes


@lru_cache(maxsize=8192)
def patterns(d):
    by={}
    for use in ('ensures','requires'):
        for n in clauses(d,use):
            core,bind=w.outer(n)
            variables=set(d.params)|set(bind)
            for pat,size in pieces(core,variables).items():
                if size<=45 and (pat[0] not in AMBIENT or size>=5):
                    by[pat]=max(by.get(pat,0),size+(3 if use=='ensures' else 0))
    return sorted(by.items(),key=lambda kv:(-kv[1],str(kv[0])))[:26]


def align(pat,term,env):
    if pat[0].startswith('$') and len(pat)==1:
        var=pat[0][1:]
        if var in env and env[var]!=term:
            return None
        return {**env,var:term}
    if pat[0]=='apply' and term[0].startswith('call:'):
        term=('apply',(term[0][5:],),*term[1:])
    if pat[0]!=term[0] or len(pat)!=len(term):
        return None
    for children in ([term[1:],term[:0:-1]] if pat[0] in FLIP and len(term)==3 else [term[1:]]):
        state=env
        for a,b in zip(pat[1:],children):
            state=align(a,b,state)
            if state is None:
                break
        if state is not None:
            return state
    return None


@lru_cache(maxsize=1024)
def parse_formula(value):
    raw=('verus! { proof fn site() ensures ('+value+'), {} }').encode()
    root=p.rep.syntax().parse(raw).root_node
    f=next((n for n in p.rep.walk(root) if n.type=='function_item'),None)
    ns=p.clause(f,'ensures') if f else []
    return p.unwrap(ns[0]) if ns and not root.has_error else None


def bank(nodes, variables):
    index=defaultdict(dict)
    text={}
    def visit(n):
        if n.type in ('quantifier_expression','closure_expression','choose_expression','block','line_comment','block_comment'):
            return
        if n.type in ('integer_literal','identifier','self','call_expression','field_expression','index_expression',
                      'binary_expression','type_cast_expression','unary_expression','boolean_literal'):
            t=tree(n,set())
            if len(n.text)<=280:
                index[t[0]][t]=None
                text[t]=clean(p.txt(n))
        for c in n.named_children:
            visit(c)
    for n in nodes:
        if n is not None:
            visit(n)
    for var in variables:
        text[(var,)]=var
    return index,text


def actual_rules(cat,t,scope,pre,post):
    nodes=[parse_formula(scope['goal']),parse_formula(scope['guard']) if scope['guard'] else None,*pre]
    index,text=bank(nodes,{**t.params,**scope['bind']})
    env={**t.params,**scope['bind']}
    ranked=[]
    ops=set(index)-AMBIENT-set(env)
    candidates=[]
    for d in cat.decls:
        if d is t or d.mode!='proof' or d.result or len(d.params)>9:
            continue
        path=std_path(cat,d) if d.library else cat.call_owner(d,t)
        if not path:
            continue
        ps=patterns(d)
        score=max((size for pat,size in ps if pat[0] in ops or
                   (pat[0] in index and any(z[0] in ops for z in w.walkterm(pat)))),default=0)
        if score:
            candidates.append((-score,d.key,d,path))
    for _,_,d,path in sorted(candidates,key=lambda v:v[:2])[:200]:
        seeds={}
        for pat,weight in patterns(d):
            if pat[0] not in index or (pat[0] in AMBIENT and not any(z[0] in ops for z in w.walkterm(pat))):
                continue
            for term in index[pat[0]]:
                state=align(pat,term,{})
                if state is None:
                    continue
                m=tuple(sorted((k,text[v]) for k,v in state.items() if k in d.params and v in text))
                if m or not d.params:
                    seeds[m]=max(seeds.get(m,0),weight)
        top=sorted(seeds,key=lambda m:(-seeds[m],-len(m),m))[:8]
        joined=dict(seeds)
        for a,b in combinations(top,2):
            am,bm=dict(a),dict(b)
            if am.keys()&bm.keys() and all(am[k]==bm[k] for k in am.keys()&bm.keys()):
                m=tuple(sorted({**am,**bm}.items()))
                joined[m]=max(joined.get(m,0),max(seeds[a],seeds[b])+.25*min(seeds[a],seeds[b]))
        complete={}
        for frozen,score in sorted(joined.items(),key=lambda x:(-x[1],-len(x[0]),x[0]))[:12]:
            known=dict(frozen)
            slots=[]
            for k,ty in d.params.items():
                if k in known:
                    v=known[k]
                    if v in env and not (compatible(ty,env[v],d) or (not d.library and ty==env[v])):
                        break
                    slots.append([v])
                else:
                    compatible_vars=[v for v,typ in env.items() if compatible(ty,typ,d) or (not d.library and ty==typ)]
                    slots.append(sorted(compatible_vars,key=lambda v:(v!=k,len(v),v))[:3])
            if len(slots)!=len(d.params):
                continue
            for vals in islice(product(*slots),12):
                mapping=dict(zip(d.params,vals))
                try:
                    pres=[render(n,mapping) for n in clauses(d,'requires')]
                    posts=[render(n,mapping) for n in clauses(d,'ensures')]
                except ValueError:
                    continue
                if not posts:
                    continue
                args=list(vals)
                if 'self' in d.params:
                    call='('+mapping['self']+').'+d.name+'('+', '.join(args[1:])+');'
                else:
                    call=path+'('+', '.join(args)+');'
                if len(call)>400:
                    continue
                collapse=len(vals)-len(set(vals))
                val=score+2*len(known)/max(1,len(vals))-2*collapse-.03*sum(map(len,vals))-.35*len(pres)
                if call not in complete or complete[call][0]<val:
                    complete[call]=(val,dict(call=call,guard=helper.conjunction(pres) if pres else '',
                                             fact=min(posts,key=len),name=d.name))
        ranked.extend(sorted(complete.values(),key=lambda x:(-x[0],x[1]['call']))[:3])
    ranked.sort(key=lambda z:(-z[0],len(z[1]['call']),z[1]['call']))
    first={}
    for _,r in ranked:
        first.setdefault(r['name'],r)
    return list({r['call']:r for r in [*list(first.values())[:5],*[v for _,v in ranked[:6]]]}.values())[:8]


def typed_observations(cat,t,base):
    post=clauses(t,'ensures')
    occupied=set(IDENT.findall(' '.join(base['post']+base['req'])))
    out=[]
    for n in post:
        sides=p.binary(n,'==') or p.binary(n,'===') or p.binary(n,'=~=')
        if not sides:
            continue
        a,b=[clean(p.txt(c)) for c in sides]
        ty=t.params.get(a) or t.params.get(b,'')
        m=re.fullmatch(r'(Seq|Set|Map)<(.+)>',ty)
        if m:
            kind,types=m.groups()
            key=helper.fresh('obs_index',occupied)
            elem=types.split(',')[0].strip()
            if kind=='Seq':
                pre='0 <= '+key+' < ('+a+').len()'
                goal='('+a+')['+key+'] == ('+b+')['+key+']'
                elem='int'
            else:
                aa,bb=('('+a+')','('+b+')')
                if kind=='Set':
                    pre=''
                    goal=aa+'.contains('+key+') <==> '+bb+'.contains('+key+')'
                else:
                    pre=''
                    goal='('+aa+'.dom().contains('+key+') <==> '+bb+'.dom().contains('+key+')) && ('+aa+'.dom().contains('+key+') ==> '+aa+'['+key+'] == '+bb+'['+key+'])'
            out.append(dict(bind={key:elem},guard=pre,goal=goal,label='collection observation'))
    return out


def build(cat,t,base):
    if not base:
        return None
    pre=clauses(t,'requires')
    qs=positive_scopes(cat,t,'requires')
    choices=[*typed_observations(cat,t,base),*[o for o in base['scopes'] if not o.get('actuals')]]
    spaces=[]
    for o in choices[:4]:
        rules=actual_rules(cat,t,o,pre,clauses(t,'ensures'))
        if len(o['goal'])>1050 or not (rules or qs or o['bind']):
            continue
        relevant=[q for q in qs if len(q.bind)<=3 and len(q.formula())<430]
        words=set(IDENT.findall(o['goal']))
        relevant.sort(key=lambda q:-len(set(IDENT.findall(q.formula())) & words))
        table=[dict(bind=q.bind,guard=q.antecedent,goal=q.conclusion) for q in relevant[:4]]
        spaces.append(dict(**{k:o[k] for k in ('bind','guard','goal','label')},rules=rules,quant=table))
    if not spaces:
        return None
    def priority(o):
        return (int(bool(o['bind'])),int(bool(o['rules'])),len(o['quant']),-len(o['goal']))
    focus=max(range(len(spaces)),key=lambda i:priority(spaces[i]))
    return dict(spaces=spaces,focus=focus,ext=base['ext'],req=base['req'],defs=base['defs'],
                params=base['params'],base=base['base'],region=base['region'])


def question(s):
    o=s['spaces'][s['focus']]
    lines=['Proof search for ONE scoped goal. Enumerate at most two alternatives. Each selects up to 3 concrete calls C and up to 2 instances of a given universal P, with expressions for its bound arguments. Optional B is one intermediate Boolean expression. Return only JSON {"plans":[{"C":[0],"I":[[0,["term"]]],"B":""}]}.',
           'Variables '+', '.join(k+':'+v for k,v in {**s['params'],**o['bind']}.items()),'Goal '+o['goal']]
    if o['guard']:
        lines.append('In scope '+o['guard'])
    for k in sorted(s['req'],key=len)[:3]:
        if len(k)<230:
            lines.append('Given '+k)
    for k in s['defs'][:1]:
        lines.append(k)
    for i,r in enumerate(o['quant']):
        lines.append('P'+str(i)+'('+', '.join(r['bind'])+'): '+(r['guard']+' ==> ' if r['guard'] else '')+r['goal'])
    for i,r in enumerate(o['rules']):
        need=(' if '+r['guard'][:80]) if r['guard'] else ''
        lines.append('C'+str(i)+' '+r['call']+need+' gives '+r['fact'][:110])
    q='\n'.join(lines)
    return q if len(q)<=3300 else None


def payload(text):
    fence=chr(96)*3
    blocks=re.findall(fence+r'(?:json)?\s*(\{.*?\})\s*'+fence,text,re.I|re.S)
    if len(blocks)>1:
        return None
    txt=blocks[0] if blocks else text.strip()
    if not txt.startswith('{'):
        return None
    import json
    try:
        return json.JSONDecoder().raw_decode(txt)[0]
    except ValueError:
        return None


def number(v,prefix,limit):
    if isinstance(v,str) and re.fullmatch(prefix+r'?\d+',v):
        v=int(v.lstrip(prefix))
    return v if type(v)==int and 0<=v<limit else None


def decode(s,reply):
    if not isinstance(reply,dict) or not isinstance(reply.get('plans'),list):
        return []
    o=s['spaces'][s['focus']]
    rows=[]
    for row in reply['plans'][:2]:
        if not isinstance(row,dict):
            continue
        cs=row.get('C',[])
        used=row.get('I',[])
        if not isinstance(cs,list) or not isinstance(used,list):
            continue
        ids=[v for k in cs[:3] if (v:=number(k,'C',len(o['rules']))) is not None]
        claims=[]
        for instance in used[:2]:
            if not isinstance(instance,list) or len(instance)!=2:
                continue
            k=number(instance[0],'P',len(o['quant']))
            args=instance[1]
            if k is None or not isinstance(args,list) or len(args)!=len(o['quant'][k]['bind']) or not all(helper.expr(x) for x in args):
                continue
            q=o['quant'][k]
            mapping=dict(zip(q['bind'],['('+v+')' for v in args]))
            statement='('+q['guard']+') ==> ('+q['goal']+')' if q['guard'] else q['goal']
            claims.append(substitute(statement,mapping))
        bridge=helper.expr(row.get('B')) if row.get('B') else None
        if bridge:
            claims.append(bridge)
        if ids or claims:
            rows.append(dict(scope=s['focus'],calls=list(dict.fromkeys(ids)),facts=claims))
    return rows


def static_plans(s):
    return [dict(scope=i,calls=list(range(min(3,len(o['rules'])))),facts=[]) for i,o in enumerate(s['spaces'])]


def packages(s,plans):
    out=[]
    for plan in plans:
        o=s['spaces'][plan['scope']]
        ids=plan['calls']
        groups=[tuple(ids),*combinations(ids,1)]
        if len(ids)>1:
            groups.extend(combinations(ids,2))
        for ks in dict.fromkeys(groups):
            for guarded in (False,True):
                calls=[]
                for k in ks:
                    r=o['rules'][k]
                    calls.append('if '+r['guard']+' { '+r['call']+' }' if guarded and r['guard'] else r['call'])
                facts=['assert(('+v+'));' for v in plan['facts']]
                for order in dict.fromkeys([tuple(facts+calls),tuple(calls+facts)]):
                    target='\n'.join(order)
                    if o['bind']:
                        stmt=introduced(Quant(o['bind'],o['guard'],o['goal'],()),target)
                    else:
                        stmt='if ('+o['guard']+') { '+target+' }' if o['guard'] else target
                    if stmt or s['ext']:
                        out.append('{\n'+stmt+'\n'+'\n'.join(s['ext'])+'\n'+s['base'][1:])
    return list(dict.fromkeys(out))
