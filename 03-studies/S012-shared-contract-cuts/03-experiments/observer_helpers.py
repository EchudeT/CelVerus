"""Compile a selected observation, induction axis and premises into bounded local proof programs."""
from itertools import combinations, product
import re

import path_induction as p
from local_cut_search import expr
from observer_laws import outer_type, ranked_rules
from quantified_interfaces import extensional
from scoped_relations import IDENT, Quant, introduced, positive_scopes, render
from system_contracts import clauses, clean
from witness_index import flat


def conjunction(xs):
    return ' && '.join('(' + x + ')' for x in xs) or 'true'


def fresh(root, occupied):
    name = root
    while name in occupied:
        name += '_'
    occupied.add(name)
    return name


def induction_axes(params, goal, rank):
    axes = [dict(label='no recursion', steps=[])]
    for k, ty in params.items():
        if not re.search(r'\b' + re.escape(k) + r'\b', goal) or k == 'self':
            continue
        if outer_type(ty) == 'Seq':
            changes = []
            for end in ('last', 'first'):
                move = k + '.drop_' + end + '()'
                rebuild = (move + '.push(' + k + '.last())' if end == 'last' else
                           'seq![' + k + '.first()] + ' + move)
                changes.append(dict(var=k, value=move, guard=k+'.len() > 0', rank=k+'.len()',
                                    expose='assert(' + k + ' =~= ' + rebuild + ');'))
            axes.append(dict(label='shorten ' + k + ' (front or back)', steps=changes))
        elif ty in ('nat', 'int', 'usize', 'u64', 'u32'):
            changes = [dict(var=k, value='((' + k + ' - 1) as ' + ty + ')', guard=k+' > 0', rank=k, expose='')]
            if rank and k in IDENT.findall(rank) and '-' in rank:
                changes.append(dict(var=k, value='((' + k + ' + 1) as ' + ty + ')', guard='('+rank+') > 0', rank=rank, expose=''))
            axes.append(dict(label='change ' + k + ' by one', steps=changes))
    return axes[:5]


def applied(node):
    if node.type != 'call_expression':
        return '', []
    fn = p.arg(node, 'function')
    args = list(p.arg(node, 'arguments').named_children)
    if fn.type == 'field_expression':
        return flat(p.arg(fn,'field')), [p.arg(fn,'value'), *args]
    return flat(fn).split('::<')[0].split('::')[-1], args


def correlated_scopes(cat, t, posts, occupied):
    scopes = []
    for clause in posts:
        for node in p.rep.walk(clause):
            name, args = applied(node)
            choices = [d for d in cat.byname.get(name,()) if d.mode=='spec' and not d.library
                       and d.module==t.module and len(d.params)==len(args) and p.arg(d.node,'body')]
            if len(choices)!=1 or any(c.type in ('closure_expression','quantifier_expression')
                                     for c in p.rep.walk(clause)):
                continue
            d = choices[0]
            formals = list(d.params)
            actual = [clean(p.txt(a)) for a in args]
            for sub in p.rep.walk(p.arg(d.node,'body')):
                rec, nxt = applied(sub)
                if rec!=name or len(nxt)!=len(args):
                    continue
                changes = {}
                for i,(k,ty) in enumerate(d.params.items()):
                    if ty in ('nat','int','usize','u64','u32') and re.fullmatch(r'\d+(?:nat|int|usize|u64|u32)?',actual[i]):
                        update=clean(p.txt(nxt[i]))
                        if update!=k:
                            key=(actual[i],ty,re.sub(r'\b'+re.escape(k)+r'\b','HOLE',update))
                            changes.setdefault(key,[]).append(i)
                for (initial,ty,_),positions in changes.items():
                    hole=fresh('obs_arg',occupied)
                    env=dict(zip(formals,actual))
                    for idx in positions:
                        env[formals[idx]]=hole
                    try:
                        value=render(nxt[positions[0]],env)
                        ranks=clauses(d,'decreases')
                        rank=render(ranks[0],env) if len(ranks)==1 else hole
                    except ValueError:
                        continue
                    if hole not in IDENT.findall(value) or value==hole:
                        continue
                    # Vary just these argument occurrences. An unrelated identical literal stays fixed.
                    raw=clause.text
                    for idx in reversed(positions):
                        a=args[idx]
                        lo,hi=a.start_byte-clause.start_byte,a.end_byte-clause.start_byte
                        raw=raw[:lo]+hole.encode()+raw[hi:]
                    goal=clean(raw.decode())
                    if len(goal)>700:
                        continue
                    descending=re.sub(r'\b'+hole+r'\b',lambda m:'('+value+')',rank)
                    if descending==rank:
                        continue
                    guard='0 <= ('+descending+') && ('+descending+') < ('+rank+')'
                    scopes.append(dict(bind={hole:ty},actuals={hole:initial},guard='',goal=goal,
                        label='generalize linked argument '+initial+' of '+name,
                        axes=[dict(label='use generalized fact',steps=[]),dict(label=hole+' -> '+value,
                            steps=[dict(var=hole,value=value,rank=rank,guard=guard,expose='')])]))
                    if len(scopes)==2:
                        return scopes
    return scopes


def local_spaces(cat, t, repository=False):
    if not t or t.mode != 'proof' or t.result:
        return None
    postnodes = clauses(t, 'ensures')
    pre_nodes = clauses(t, 'requires')
    if not postnodes:
        return None
    signature = p.arg(t.node, 'parameters')
    original = p.arg(t.node, 'body')
    if not signature or not original or p.arg(t.node, 'where_clause'):
        return None
    post = [clean(p.txt(n)) for n in postnodes]
    if sum(map(len, post)) > 3800:
        return None
    req = [clean(p.txt(n)) for n in pre_nodes]
    rank = next((clean(p.txt(n)) for n in clauses(t, 'decreases')), '')
    scopes = [dict(bind={}, guard='', goal=conjunction(post), label='entire postcondition')]
    for q in positive_scopes(cat, t, 'ensures'):
        if q.bind and all(q.bind.values()) and len(q.formula()) <= 650:
            scopes.append(dict(bind=q.bind, guard=q.antecedent, goal=q.conclusion, label='one quantified observation'))
            if len(scopes) == 3:
                break
    occupied = set(IDENT.findall(' '.join(req+post))) | set(t.params)
    scopes.extend(correlated_scopes(cat,t,postnodes,occupied))
    for n in postnodes:
        sides = p.binary(n, '<==>') or p.binary(n, '==>')
        if sides and len(scopes) < 4:
            forward = [tuple(clean(p.txt(c)) for c in sides)]
            if p.binary(n, '<==>'):
                forward += [(forward[0][1], forward[0][0])]
            for a,b in forward:
                scopes.append(dict(bind={}, guard=a, goal=b, label='one implication'))
    for n in postnodes:
        sides = p.binary(n, '==') or p.binary(n, '===')
        if not sides or len(scopes) >= 5:
            continue
        left,right = map(lambda c:clean(p.txt(c)), sides)
        ty = t.params.get(left, '') or t.params.get(right,'')
        mat = re.fullmatch(r'spec_fn\(([^,()]+)\)\s*->.+', ty)
        if mat:
            k = fresh('obs_key', occupied)
            scopes.append(dict(bind={k:mat[1].strip()},guard='',goal='('+left+')('+k+') == ('+right+')('+k+')',
                               label='pointwise function equality'))
    helper = fresh('proof_observe_'+t.name, {d.name for d in cat.decls if not d.library})
    generics = p.arg(t.node, 'type_parameters')
    params = dict(t.params)
    # Rule IDs have one meaning in every scope; bindings local to another observer never become arguments.
    rules = ranked_rules(cat,t,params,postnodes,pre_nodes)
    for scope in scopes:
        if 'axes' not in scope:
            scope['axes'] = induction_axes({**params, **scope['bind']}, scope['goal']+' '+scope['guard'], rank)
    defs = []
    for n in (*postnodes, *pre_nodes):
        for v in p.rep.walk(n):
            if v.type != 'call_expression':
                continue
            fn = p.arg(v, 'function')
            name = flat(p.arg(fn,'field')) if fn.type=='field_expression' else flat(fn).split('::')[-1]
            matches = [d for d in cat.byname.get(name,()) if not d.library and d.mode=='spec' and d.module==t.module and p.arg(d.node,'body')]
            if len(matches) == 1:
                d = matches[0]
                definition = clean(p.txt(p.arg(d.node,'body')))
                if len(definition) <= 210 and 'unimplemented!' not in definition:
                    value = name+'('+', '.join(d.params)+') = '+definition
                    if value not in defs:
                        defs.append(value)
    return dict(scopes=scopes, rules=rules, req=req, post=post, params=params,
                signature=p.txt(signature)[1:-1].strip().rstrip(','),
                generic=p.txt(generics) if generics else '', generic_args=list(t.generics),
                helper=helper, method='self' in params, associated=bool(t.kind),
                base='{}' if repository else p.txt(original), ext=extensional(t), defs=defs[:2],
                region=[original.start_byte,original.end_byte])


def prompt(s):
    if not s:
        return None
    lines=['Enumerate up to two proof plans for ONE local theorem. Choose observation S and induction axis A (0=direct); L selects up to two law IDs. Optional B is one intermediate Boolean expression in the indicated variables. The compiler builds the helper, recursion, law combinations and Verus code.',
           'Return JSON {"plans":[{"S":0,"A":0,"L":[],"B":""}]}.',
           'Variables '+', '.join(k+':'+v for k,v in s['params'].items())]
    for i,o in enumerate(s['scopes']):
        g=('if '+o['guard']+' then ' if o['guard'] else '')+o['goal']
        if len(g)>580:
            if i==0 and len(s['scopes'])==1:
                return None
            g=g[:275]+' ... '+g[-130:]
        names=', '.join(k+':'+t for k,t in o['bind'].items())
        lines.append('S'+str(i)+' '+o['label']+' '+names+' '+g+' | '+', '.join(str(j)+' '+a['label'] for j,a in enumerate(o['axes'])))
    for req in sorted(s['req'],key=len)[:3]:
        if len(req)<=320:
            lines.append('Given '+req)
    if s['defs']:
        lines.append('Definition '+s['defs'][0])
    for i,r in enumerate(s['rules']):
        clause=r['fact']
        lines.append('L'+str(i)+' '+r['name'].split('::')[-1]+' : '+(clause if len(clause)<=135 else clause[:132]+'...'))
    text='\n'.join(lines)
    return text if len(text)<=3400 else None


def decode(s,payload):
    plans=[]
    if not isinstance(payload,dict) or not isinstance(payload.get('plans'),list):
        return plans
    for row in payload['plans'][:2]:
        if not isinstance(row,dict):
            continue
        i,j,ids=row.get('S'),row.get('A'),row.get('L',[])
        if type(i)!=int or not 0<=i<len(s['scopes']) or type(j)!=int or not 0<=j<len(s['scopes'][i]['axes']):
            continue
        if not isinstance(ids,list) or len(ids)>2 or any(type(k)!=int or not 0<=k<len(s['rules']) for k in ids):
            continue
        raw=row.get('B','')
        if not isinstance(raw,str):
            continue
        bridge=expr(raw) if raw else ''
        if raw and not bridge:
            continue
        plan=dict(S=i,A=j,L=list(dict.fromkeys(ids)),B=bridge)
        if plan not in plans:
            plans.append(plan)
    return plans


def deterministic(s):
    obs=int(len(s['scopes'])>1)
    axis=int(len(s['scopes'][obs]['axes'])>1)
    return [dict(S=0,A=0,L=list(range(min(2,len(s['rules'])))),B=''),
            dict(S=obs,A=axis,L=list(range(min(1,len(s['rules'])))),B='')]


def law_packages(s, selected):
    # Local search includes the pair and each singleton, both trigger-driven and explicit.
    out=['']
    groups=[tuple(selected),*combinations(selected,1)] if selected else []
    for group in groups:
        opts=[s['rules'][k]['options'] for k in group]
        for i in range(max(map(len,opts),default=0)):
            out.append('\n'.join(o[min(i,len(o)-1)] for o in opts))
    return list(dict.fromkeys(out))


def proof_parts(s, plan):
    obs=s['scopes'][plan['S']]
    axis=obs['axes'][plan['A']]
    parameters={**s['params'],**obs['bind']}
    arguments=[k for k in parameters if k!='self']
    helper=s['helper']+'_s'+str(plan['S'])+'_a'+str(plan['A'])
    prefix='self.' if s['method'] else ('Self::' if s['associated'] else '')
    callee=prefix+helper+('::<'+', '.join(s['generic_args'])+'>' if s['generic_args'] else '')
    extras=', '.join(k+': '+v for k,v in obs['bind'].items())
    signature=', '.join(x for x in (s['signature'],extras) if x)
    requires=[*s['req'],*([obs['guard']] if obs['guard'] else [])]
    def at_scope(stmts):
        if obs['bind']:
            return introduced(Quant(obs['bind'],obs['guard'],obs['goal'],()),stmts)
        return 'if ('+obs['guard']+') { '+stmts+' }' if obs['guard'] else stmts
    laws=law_packages(s,plan['L'])
    bridges=['']
    if plan['B']:
        bridges.append('assert(('+plan['B']+'));')
    outputs=[]
    for statements in reversed(laws):
        for bridge in reversed(bridges):
            support='\n'.join(x for x in (statements,bridge) if x)
            if not axis['steps']:
                if support or obs['bind'] or obs['guard'] or s['ext']:
                    outputs.append((at_scope(support)+'\n'+'\n'.join(s['ext']), ''))
                for test,tactic in [(r'[%*/]', 'nonlinear_arith'),(r'<<|>>|(?<!&)&(?!&)|\^','bit_vector')]:
                    if re.search(test,obs['goal']+' '+' '.join(requires)) and len(obs['goal'])<650:
                        claim='('+conjunction(requires)+') ==> ('+obs['goal']+')' if requires else obs['goal']
                        outputs.append((at_scope(support+'\nassert(('+claim+')) by ('+tactic+');'), ''))
                continue
            call=callee+'('+', '.join(obs.get('actuals',{}).get(v,v) for v in arguments)+');'
            for step in axis['steps']:
                k,val=step['var'],step['value']
                recurse=callee+'('+', '.join(val if v==k else v for v in arguments)+');'
                next_req=[re.sub(r'(?<![\w.:])'+re.escape(k)+r'\b',lambda m:'('+val+')',q) for q in requires
                          if k in IDENT.findall(q)]
                guard=conjunction(next_req)
                induction=('if '+step['guard']+' {\n'+step['expose']+'\n'
                           +('if '+guard+' { '+recurse+' }' if next_req else recurse)+'\n}')
                header='proof fn '+helper+s['generic']+'('+signature+')\n'
                if requires:
                    header+='requires '+', '.join(requires)+',\n'
                header+='ensures '+obs['goal']+',\ndecreases '+step['rank']+',\n'
                caller=call if obs.get('actuals') else at_scope(call)
                outputs.append((caller+'\n'+'\n'.join(s['ext']), header+
                               '{\n'+statements+'\n'+induction+'\n'+bridge+'\n}'))
    return list(dict.fromkeys(outputs))


def compile_plans(s, plans):
    menus=[proof_parts(s,plan) for plan in plans]
    packets=[(piece,) for menu in menus for piece in menu]
    if len(menus)==2 and plans[0]['S']!=plans[1]['S']:
        packets=list(product(*(m[:2] for m in menus)))+packets
    candidates=[]
    for packet in packets:
        code='{\n'+'\n'.join(dict.fromkeys(body for body,_ in packet))+'\n'+s['base'][1:]
        helpers='\n'.join(dict.fromkeys(h for _,h in packet if h))
        candidates.append(code+('\n'+helpers if helpers else ''))
    return list(dict.fromkeys(candidates))
