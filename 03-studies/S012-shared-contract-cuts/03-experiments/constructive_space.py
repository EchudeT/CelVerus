"""Search finite witness constructions and carry postcondition observations through executable code."""
from itertools import combinations, permutations, product
import re

import path_induction as p
import witness_index as w
from local_cut_search import expr
from observer_helpers import conjunction, fresh
from scoped_relations import IDENT, Quant, introduced, positive_scopes, render
from system_contracts import clauses, clean


def subst(text,env):
    return re.sub(r'(?<![\w.:])\b[A-Za-z_]\w*',lambda m:env.get(m[0],m[0]),text)


def stable_text(text):
    return re.sub(r'#\s*!?\[\s*(?:auto|trigger(?:\([^\n]*?\))?)\s*\]','',text)


def witness(cat,t):
    ret=p.arg(t.node,'return_type')
    if not ret or ret.type!='named_return_type' or len(ret.named_children)!=2:
        return None
    name,node=ret.named_children
    var=w.flat(name)
    tests=clauses(t,'ensures')
    if not tests or not re.fullmatch(r'\w+',var) or len(t.params)>12:
        return None
    ty=w.flat(node)
    components=[w.flat(c) for c in node.named_children] if node.type=='tuple_type' else [ty]
    if not 1<=len(components)<=3:
        return None
    # A proof-valued hole can contain the benchmark's failed placeholder. The new proof constructs its return.
    goal=conjunction([stable_text(clean(p.txt(n))) for n in tests])
    pre=[clean(p.txt(n)) for n in clauses(t,'requires')]
    occupied=set(IDENT.findall(goal+' '+' '.join(pre)))|set(t.params)
    names=[fresh('obs_w'+str(i),occupied) for i in range(len(components))]
    def rename(x):
        for i,local in enumerate(names):
            x=re.sub(r'\b'+re.escape(var)+r'\s*\.\s*'+str(i)+r'\b',local,x)
        if len(names)==1:
            return subst(x,{var:names[0]})
        return x
    atoms=[rename(stable_text(clean(p.txt(n)))) for n in tests]
    proposals={k:[] for k in names}
    sets={k:m[1] for k,v in t.params.items() if (m:=re.fullmatch(r'Set<(.+)>',v))}
    for k,kind in zip(names,components):
        for v,typ in t.params.items():
            if typ==kind:
                proposals[k].append(v)
        for source,value in sets.items():
            if value==kind:
                proposals[k].append(source+'.choose()')
        for n in tests:
            for child in p.rep.walk(n):
                eq=next((z for op in ('==','=~=','===') if (z:=p.binary(child,op))),None)
                if eq:
                    a,b=[rename(clean(p.txt(v))) for v in eq]
                    for lhs,rhs in ((a,b),(b,a)):
                        if lhs==k and k not in IDENT.findall(rhs):
                            proposals[k].insert(0,rhs)
        if kind in ('int','nat','usize','u64','u32'):
            proposals[k].extend(['0','1'])
    ext=[]
    for a,b in combinations(t.params,2):
        if t.params[a]==t.params[b] and a in IDENT.findall(goal+' '+' '.join(pre)) and b in IDENT.findall(goal+' '+' '.join(pre)):
            ext.append('assert(('+a+') =~= ('+b+'));')
    for k in sets:
        ext.append('assert(('+k+') =~= Set::empty());')
    fold=[dict(set=k,ty=v) for k,v in sets.items() if len(names)==1 and components[0]==v and v in ('nat','int')]
    return dict(kind='witness',var=var,ty=ty,components=components,names=names,goal=goal,pre=pre,
                params=t.params,atoms=atoms,proposals={k:list(dict.fromkeys(v))[:6] for k,v in proposals.items()},
                ext=ext[:6],fold=fold,helper=fresh('proof_bound_'+t.name,{d.name for d in cat.decls if not d.library}),
                prefix='Self::' if t.kind else '')


def fold_body(s,source,side,delta):
    ty,container=source['ty'],source['set']
    name=s['helper']+('_upper' if side=='upper' else '_lower')
    call=s['prefix']+name
    order='<=' if side=='upper' else '>='
    extreme='>' if side=='upper' else '<'
    top=call+'('+container+')'
    ret=top if delta==0 else '(('+top+(' + 1' if delta>0 else ' - 1')+') as '+ty+')'
    return ('{\nlet bound = '+top+';\n'+(ret.replace(top,'bound'))+'\n}\nproof fn '+name+
            '(items: Set<'+ty+'>) -> (limit: '+ty+')\nrequires items.finite(),\n'+
            'ensures forall |e: '+ty+'| #[trigger] items.contains(e) ==> e '+order+' limit,\ndecreases items.len(),\n'+
            '{\nif items.is_empty() { 0 } else {\nlet elem = items.choose();\nlet rest = items.remove(elem);\n'+
            'assert(items.contains(elem));\nlet tail = '+call+'(rest);\nlet value = if elem '+extreme+' tail { elem } else { tail };\n'+
            'assert forall |e: '+ty+'| items.contains(e) implies e '+order+' value by { if e != elem { assert(rest.contains(e)); } }\nvalue\n}\n}')


def witness_menu(s,plans):
    out=[]
    names=s['names']
    binding=s['var']+': '+s['ty']
    exists='exists |'+binding+'| #![auto] '+s['goal']
    choice='choose |'+binding+'| #![auto] '+s['goal']
    for plan in plans:
        mode=plan['mode']
        facts=['assert(('+f+'));' for f in plan.get('facts',[])]
        if mode=='choose':
            out.append('{\n'+'\n'.join(facts)+'\n'+choice+'\n}')
            for ext in [s['ext'],*([x] for x in s['ext'])]:
                out.append('{\n'+'\n'.join(facts)+'\nif !('+exists+') {\n'+'\n'.join(ext)+'\nassert(false);\n}\n'+choice+'\n}')
        elif mode in ('upper','lower'):
            for source in s['fold']:
                for delta in (0,1,-1):
                    out.append(fold_body(s,source,mode,delta))
        elif mode=='build':
            terms=plan.get('terms',[])
            for order in permutations(range(len(names))):
                options=[([terms[i]] if i<len(terms) and terms[i] else s['proposals'][names[i]]) for i in order]
                count=0
                for values in product(*options):
                    bound=set()
                    assignments=[]
                    for i,term in zip(order,values):
                        if set(names)&set(IDENT.findall(term))-bound:
                            break
                        assignments.append('let '+names[i]+': '+s['components'][i]+' = '+term+';')
                        bound.add(names[i])
                    if len(bound)!=len(names):
                        continue
                    result=names[0] if len(names)==1 else '('+', '.join(names)+')'
                    out.append('{\n'+'\n'.join(assignments+facts)+'\n'+result+'\n}')
                    count+=1
                    if count==8:
                        break
    return list(dict.fromkeys(out))


def executable(cat,t,body):
    if not body or not clauses(t,'ensures'):
        return None
    orig=p.txt(body)
    req=[stable_text(clean(p.txt(n))) for n in clauses(t,'requires')]
    post=[stable_text(clean(p.txt(n))) for n in clauses(t,'ensures')]
    if len(orig)>12000:
        return None
    ret=p.arg(t.node,'return_type')
    result=w.flat(ret.named_children[0]) if ret and ret.type=='named_return_type' else ''
    loops=[]
    for n in p.rep.walk(body):
        if n.type not in ('for_expression','while_expression'):
            continue
        block=p.arg(n,'body')
        if not block or 'invariant' in n.text[:block.start_byte-n.start_byte].decode():
            continue
        if n.type=='for_expression':
            k=w.flat(p.arg(n,'pattern'))
            bounds=p.arg(n,'value')
            if not bounds or bounds.type!='range_expression' or len(bounds.named_children)!=2:
                continue
            a,b=map(w.flat,bounds.named_children)
        else:
            cond=p.binary(p.arg(n,'condition'),'<')
            if not cond:
                continue
            k,b=map(w.flat,cond)
            a='0'
        if not re.fullmatch(r'\w+',k):
            continue
        stable=[re.sub(r'\bold\((\w+)\)',r'\1',x) for x in req if len(x)<280]
        stable.extend(x for x in post if len(x)<130 and x.endswith(')') and not x.startswith('forall') and
                      not (result and result in IDENT.findall(x)) and 'old(' not in x and '==' not in x)
        prefix=[]
        for q in positive_scopes(cat,t,'ensures'):
            if not q.antecedent:
                continue
            # Only replace a bound in an upper-limit comparison; preserve lower bounds and all other terms.
            pat=r'(<\s*)'+re.escape(b)+r'(?![\w.(])'
            new,nsubs=re.subn(pat,lambda m:m[1]+'('+k+' as int)',q.antecedent)
            if nsubs:
                binder=', '.join(v+(': '+ty if ty else '') for v,ty in q.bind.items())
                prefix.append('forall |'+binder+'| ('+new+') ==> ('+q.conclusion+')')
        loops.append(dict(index=k,lo=a,hi=b,at=block.start_byte-body.start_byte,
                          stable=list(dict.fromkeys(stable)),prefix=list(dict.fromkeys(prefix)),
                          step=clean(p.txt(block))[:430]))
    exits=[]
    for n in p.rep.walk(body):
        if n.type=='return_expression':
            tail=n.named_children[0] if n.named_children else None
            exits.append(dict(at=n.start_byte-body.start_byte,value=w.flat(tail) if tail else ''))
    if body.named_children:
        tail=body.named_children[-1]
        if tail.type in ('identifier','field_expression','struct_expression'):
            exits.append(dict(at=tail.start_byte-body.start_byte,value=w.flat(tail)))
    definitions=[]
    for n in clauses(t,'ensures'):
        for child in p.rep.walk(n):
            head,_=p.call(child)
            key=head.split('.')[-1].split('::')[-1]
            defs=[d for d in cat.byname.get(key,()) if d.mode=='spec' and not d.library and p.arg(d.node,'body')]
            if len(defs)==1:
                raw=clean(p.txt(p.arg(defs[0].node,'body')))
                if len(raw)<=410:
                    definitions.append(defs[0].name+' = '+raw)
    return dict(kind='exec',base=orig,params=t.params,pre=req,post=post,result=result,
                loops=loops[:2],exits=exits,defs=list(dict.fromkeys(definitions))[:2])


def exec_menu(s,plans):
    out=[]
    for plan in plans:
        if plan['mode']=='loop':
            for loop in s['loops']:
                extent=loop['lo']+' <= '+loop['index']+' <= '+loop['hi']
                facts=plan.get('facts',[])
                for inv in ([extent,*loop['stable'],*loop['prefix'],*facts],
                            [*loop['stable'],*loop['prefix'],*facts], [extent,*loop['prefix'],*facts]):
                    if not inv:
                        continue
                    raw=s['base'].encode(); pos=loop['at']
                    edit='\ninvariant\n'+',\n'.join(dict.fromkeys(inv))+',\n'
                    out.append((raw[:pos]+edit.encode()+raw[pos:]).decode())
        elif plan['mode']=='exit':
            raw=s['base'].encode()
            for item in sorted(s['exits'],key=lambda e:-e['at']):
                value=item['value']
                ctx={s['result']:'('+value+')'} if s['result'] and value else {}
                lines=[subst(v,ctx) for v in plan.get('facts',[])]
                for post in s['post']:
                    if ' == ' in post and not post.startswith('forall'):
                        a,b=subst(post,ctx).split(' == ',1)
                        lines.append('('+a+') =~= ('+b+')')
                edit='proof {\n'+'\n'.join('assert(('+v+'));' for v in lines)+'\n}\n'
                raw=raw[:item['at']]+edit.encode()+raw[item['at']:]
            if raw!=s['base'].encode():
                out.append(raw.decode())
    return list(dict.fromkeys(out))


def build(cat,t):
    if not t:
        return None
    b=p.arg(t.node,'body')
    if not b:
        return None
    s=witness(cat,t) if t.mode=='proof' and t.result else executable(cat,t,b) if t.mode=='exec' else None
    if s:
        s['region']=[b.start_byte,b.end_byte]
    return s


def question(s):
    if s['kind']=='witness':
        lines=['Enumerate up to two local witness constructions. Modes: choose (postcondition witness), build (component terms in the displayed names), upper/lower (fold a finite set for a numeric bound; engine tries offsets). Up to two Boolean facts. JSON {"plans":[{"mode":"build","terms":["expr"],"facts":[]}]}',
               'Variables '+str(s['params']),'Return '+s['var']+': '+s['ty'],'Must show '+s['goal'],
               'Components '+str(s['proposals'])]
    else:
        lines=['Enumerate up to two plans at this program point: loop = invariants relating the processed prefix to the goal, exit = local Boolean facts at returns. Engine preserves executable statements. Add at most two Boolean facts. JSON {"plans":[{"mode":"loop","facts":["expr"]}]}',
               'Variables '+str(s['params']),'Goal '+'; '.join(s['post'])]
        for o in s['loops']:
            lines.append('Loop '+o['index']+' in '+o['lo']+'..'+o['hi']+' '+o['step'])
            lines.append('Automatic invariants '+str(o['prefix']+o['stable'])[:510])
        lines+=s['defs']
        if not s['loops']:
            lines.append('Body '+clean(s['base'])[:680])
    lines+=['Given '+v for v in sorted(s['pre'],key=len)[:4] if len(v)<=350]
    text='\n'.join(lines)
    return text if len(text)<=2600 else None


def decode(s,obj):
    if not isinstance(obj,dict) or not isinstance(obj.get('plans'),list):
        return []
    plans=[]
    modes=('choose','build','upper','lower') if s['kind']=='witness' else ('loop','exit')
    for v in obj['plans'][:2]:
        if not isinstance(v,dict) or v.get('mode') not in modes:
            continue
        args=v.get('terms',[])
        facts=v.get('facts',[])
        if not isinstance(args,list) or not isinstance(facts,list):
            continue
        vals=[expr(x) for x in args]
        if not all(vals):
            continue
        allowed=[]
        for f in facts[:2]:
            # Permit quantified invariant expressions parsed as a single formula, without ghost statements.
            if expr(f):
                allowed.append(f)
            elif isinstance(f,str) and f.startswith('forall') and len(f)<=400 and not re.search(r'[;{}#]|\\|\b(?:assume|admit|unsafe|external|proof|macro|include)\b',f):
                from substitution_space import parse_formula
                if parse_formula(f) is not None:
                    allowed.append(f)
        plans.append(dict(mode=v['mode'],terms=vals,facts=allowed))
    return plans


def static(s):
    if s['kind']=='exec':
        return [dict(mode='loop'),dict(mode='exit')]
    return [dict(mode='choose'),dict(mode='build'),dict(mode='upper'),dict(mode='lower')]


def packages(s,plans):
    return (witness_menu if s['kind']=='witness' else exec_menu)(s,plans)
