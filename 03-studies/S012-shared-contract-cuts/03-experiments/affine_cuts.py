"""Infer endpoint cuts from public adjacent-step contracts and compile distance induction."""
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations, product
import json
import re

import path_induction as p
from path_induction import header

RUN = p.STUDY/'04-results/20261119-006'
OUT = RUN/'01-outputs'
OPS = ('<', '>', '!=')


def save(stem, value):
    p.rep.dump(OUT/(stem+'.json'), value)


def text(n):
    return p.plain(p.txt(n))


def binary(n, ops):
    for op in ops:
        sides = p.binary(n, op)
        if sides:
            return op, sides
    return None, ()


def comparison(n, local):
    op, sides = binary(n, OPS)
    if sides:
        return op, [text(s) for s in sides]
    name, args = p.call(n)
    callee = local.get(name.removeprefix('self.'))
    if not callee or not name.startswith('self.'):
        return None, ()
    block = p.arg(callee.node, 'body')
    if len(block.named_children) != 1:
        return None, ()
    op, sides = binary(block.named_children[0], OPS)
    formals = p.params(p.arg(callee.node, 'parameters'))
    if len(formals) != len(args) or not sides:
        return None, ()
    subst = {x: text(a) for (x,_), a in zip(formals,args)}
    return op, [re.sub(r'\b\w+\b',lambda m: subst.get(m[0],m[0]),text(s)) for s in sides]


def projection(expr, var, local):
    for method in re.findall(r'self\.(\w+)\(',expr):
        if method not in local:
            continue
        declaration = local[method].node
        formals = p.params(p.arg(declaration,'parameters'))
        block = p.arg(declaration,'body')
        if len(formals) == 1 and len(block.named_children) == 1:
            expr = re.sub(r'self\.'+method+r'\(([^()]+)\)',lambda m: p.replace(
                text(block.named_children[0]),formals[0][0],'('+m[1]+')'),expr)
    return p.normal_projection(expr,var)


def adjacent(defs, shape):
    found = set()
    for _, block in defs:
        for n in p.rep.walk(block):
            if n.type != 'quantifier_expression':
                continue
            binder = next(c for c in n.named_children if c.type=='closure_parameters')
            names = p.params(binder)
            if len(names) != 1:
                continue
            var = names[0][0]
            aliases = {text(p.arg(c,'pattern')):text(p.arg(c,'value')) for c in p.rep.walk(n)
                       if c.type=='let_declaration' and p.arg(c,'value')}
            for c in p.rep.walk(n):
                name, args = p.call(c)
                if '::' not in name or len(args) != 2:
                    continue
                offsets = [p.normal_projection(aliases.get(text(a),text(a)),var) for a in args]
                if all(o and o[0]==shape for o in offsets):
                    delta = offsets[1][1]-offsets[0][1]
                    if abs(delta)==1:
                        found.add((name,delta))
    return sorted(found)


def describe(it, items):
    ensures = p.clause(it.node,'ensures')
    q = p.quant(ensures[0]) if len(ensures)==1 else None
    if not q or len(q[0])!=2:
        return 'outside_two_typed_indices', None
    binders, guard, conclusion = q
    (a,t),(b,u) = binders
    if t!=u:
        return 'different_index_types',None
    cond = text(guard)
    if re.search(r'\b'+a+r'\s*<\s*'+b+r'\b',cond):
        lower,upper = a,b
    elif re.search(r'\b'+b+r'\s*<\s*'+a+r'\b',cond):
        lower,upper = b,a
    else:
        return 'no_strict_index_order',None
    defs,local = p.dependencies(it,items)
    op,ends = comparison(conclusion,local)
    if not ends:
        return 'outside_endpoint_comparison',None
    terms = {}
    shapes = set()
    for expr in ends:
        vs = [v for v in (a,b) if re.search(r'\b'+v+r'\b',expr)]
        if len(vs)!=1:
            return 'nonseparable_endpoints',None
        v, = vs
        shape = projection(expr,v,local)
        if not shape:
            return 'unmatched_projection',None
        terms[v]=expr
        shapes.add(shape)
    if len(terms)!=2 or len(shapes)!=1:
        return 'distinct_projections',None
    edges = adjacent(defs,next(iter(shapes))[0])
    if len(edges)!=1:
        return 'no_unique_affine_edge',None
    edge,direction = edges[0]
    start,end = (lower,upper) if direction==1 else (upper,lower)
    norm = op if terms[start]==ends[0] else {'<':'>','>':'<','!=':'!='}[op]
    return 'eligible',dict(name=it.name,file=it.file,binders=binders,guard=cond,params=text(p.arg(it.node,'parameters'))[1:-1],
                           inputs=[v for v,_ in p.params(p.arg(it.node,'parameters'))],receiver=bool(it.owner),
                           req=[text(n) for n in p.clause(it.node,'requires')],goal=text(conclusion),edge=edge,
                           start=start,end=end,terms=terms,type=t,direction=direction,relation=norm,
                           definitions=[key for key,_ in defs])


@dataclass(frozen=True)
class Law:
    feature: str
    low: int | None
    high: int | None
    method: str
    requirements: tuple
    reverse: bool


def feature(n, parent, child):
    n = p.unwrap(n)
    for name in (parent,child):
        if text(n)==name:
            return 'id',name,0
    method,args = p.call(n)
    if method.startswith('Self::') and len(args)==1 and text(args[0]) in (parent,child):
        return method[6:],text(args[0]),0
    op,terms = binary(n,('+','-'))
    if terms and terms[1].type=='integer_literal' and text(terms[1]).isdigit():
        base = feature(terms[0],parent,child)
        if base:
            return base[0],base[1],base[2]+(1 if op=='+' else -1)*int(text(terms[1]))
    return None


def edge_laws(items, edge):
    owner,kind = edge.rsplit('::',1)
    laws = []
    for it in items:
        if it.owner!=owner or not re.search(r'\bpub\s+(?:broadcast\s+)?proof fn',header(it)):
            continue
        pp=p.params(p.arg(it.node,'parameters'))
        if len(pp)!=2 or pp[0][1]!=pp[1][1]:
            continue
        names = [v for v,_ in pp]
        req = [p.atom(n,names) for n in p.clause(it.node,'requires')]
        edge_req = [r for r in req if r and len(r)==3 and r[0]==kind]
        if len(edge_req)!=1 or any(r is None or (len(r)!=2 and r!=edge_req[0]) for r in req):
            continue
        _,pa,ch = edge_req[0]
        if set((pa,ch))!=set(names):
            continue
        pre=tuple((r[0],r[1]==pa) for r in req if len(r)==2)
        for e in p.clause(it.node,'ensures'):
            op,sides=binary(e,('==','<','>','<=','>='))
            if not sides:
                continue
            l,r = (feature(s,pa,ch) for s in sides)
            if not l or not r or l[0]!=r[0] or l[1]==r[1]:
                continue
            if l[1]!=pa:
                l,r=r,l
                op={'==':'==','<':'>','>':'<','<=':'>=','>=':'<='}[op]
            d=l[2]-r[2]
            low=d+int(op=='<') if op in ('<','<=','==') else None
            high=d-int(op=='>') if op in ('>','>=','==') else None
            laws.append(Law(l[0],low,high,it.name,pre,names[0]!=pa))
    return sorted(set(laws), key=lambda law:(law.feature,law.method))


def vectors(laws):
    features=sorted({l.feature for l in laws},key=lambda f:(f!='id',f))
    for n in (1,2):
        for subset in combinations(features,n):
            for coeffs in product((1,-1),repeat=n):
                yield tuple(zip(subset,coeffs))


def bindings(vec,laws):
    options=[]
    for f,w in vec:
        choices=[]
        for l in laws:
            bound=l.low if w>0 else l.high
            if l.feature==f and bound is not None:
                choices.append((w*bound,l))
        options.append(choices)
    for binding in product(*options):
        rate=sum(k for k,_ in binding)
        if rate>0:
            yield rate,tuple(l for _,l in binding)


def compile_cut(c,vector,rate,laws,emit_feature=None):
    s,t=c['start'],c['end']
    owner=c['edge'].rsplit('::',1)[0]
    direction=c['direction']
    prev=f'({t} {"-" if direction==1 else "+"} 1)'
    if c['type']!='int':
        prev=f'({prev} as {c["type"]})'
    root,tip=c['terms'][s],c['terms'][t]
    before=p.replace(tip,t,prev)
    distance=f'(({t} as int) - ({s} as int))' if direction==1 else f'(({s} as int) - ({t} as int))'
    def score(e):
        def term(f):
            raw=(emit_feature(f,e) if emit_feature else
                 (e if f=='id' else f'{owner}::{f}({e})'))
            return f'({raw} as int)'
        return '('+' + '.join(('' if w==1 else '-')+term(f) for f,w in vector)+')'
    name='i036_rank_'+c['name']
    bound=', '.join(f'{v}: {u}' for v,u in c['binders'])
    params=', '.join(x for x in (c['params'],bound) if x)
    names=[*c['inputs'],*(v for v,_ in c['binders'])]
    def invoke(advance):
        args=', '.join(prev if advance and v==t else v for v in names)
        return ('self.' if c['receiver'] else '')+name+'('+args+');'
    calls=[f'assert({c["edge"]}({before}, {tip}));']
    for law in laws:
        calls.extend(f'assert({owner}::{fn}({before if isparent else tip}));' for fn,isparent in law.requirements)
        args=(tip,before) if law.reverse else (before,tip)
        calls.append(f'{owner}::{law.method}({", ".join(args)});')
    helper=(f'proof fn {name}({params})\nrequires '+', '.join([*c['req'],c['guard']])+
            f',\nensures {score(tip)} - {score(root)} >= {rate} * {distance},\ndecreases {distance},\n'+'{\n'+
            '\n'.join(dict.fromkeys(calls))+f'\nif {prev} != {s} '+'{\n'+invoke(True)+'\n}\n}')
    body='{\nassert forall|'+bound+'| '+c['guard']+' implies #[trigger] '+c['goal']+' by {\n'+invoke(False)+'\n};\n}'
    # For numeric comparisons use a term trigger on each endpoint, as in the source.
    if not c['receiver']:
        body='{\nassert forall|'+bound+'| #![trigger '+root+', '+tip+'] '+c['guard']+' implies '+c['goal']+' by {\n'+invoke(False)+'\n};\n}'
    return body,helper


def load_cohort(*,save_audit=True):
    index,items=p.inventory()
    lookup={(it.file,it.name,it.node.start_point.row+1):it for it in items}
    cohort=[]
    audit=[]
    for entry in index:
        key=entry['file'],entry['name'],entry['line']
        state,c=('inactive',None) if not entry['active'] else ('external',None)
        if entry['active'] and not entry['external_body']:
            state,c=describe(lookup[key],items)
            if c:
                cohort.append((lookup[key],c,edge_laws(items,c['edge'])))
        audit.append(dict(file=key[0],name=key[1],stage=state))
    if save_audit:
        save('screen',dict(counts=dict(Counter(row['stage'] for row in audit)),rows=audit))
    return items,cohort
