"""Compile a bounded local fact or lemma-argument proposal at a program-selected proof site."""
from itertools import combinations
import re

import path_induction as p
from quantified_interfaces import extensional, heads, infer_generics
from scoped_relations import positive_scopes, introduced, Quant, compact
from system_contracts import clauses, clean
from witness_index import flat

BAN=re.compile(r'\b(?:admit|assume|axiom|external|unsafe|exec|proof|assert|ensures|requires|return|panic|unimplemented|broadcast|reveal|forall|exists|choose|let|verifier|while|fn|loop|include)\b|[;{}#$"\'\\]|//|/\*')
IDENT=re.compile(r'[A-Za-z_]\w*')


def symbols(expr):
    return set(IDENT.findall(expr))


def shortlist(cat,t,focus):
    rows=[]
    keys=symbols(focus)
    roots=set(t.params)
    for d in cat.rules:
        if d is t or d.library or d.result or len(d.params)>12:
            continue
        path=cat.call_owner(d,t)
        if not path or ('self' in d.params and (d.owner!=t.owner or 'self' not in roots)):
            continue
        subs=infer_generics(d,t)
        if subs is None:
            continue
        post=[clean(p.txt(n)) for n in clauses(d,'ensures')]
        matches=set().union(*(heads(n) for n in clauses(d,'ensures')))&keys
        if not matches or not post:
            continue
        if subs:
            path+='::<'+', '.join(subs[k] for k in d.generics)+'>'
        goal=max(post,key=lambda x:(len(symbols(x)&keys),-len(x)))
        score=4*len(matches)+min(5,len(d.params.keys()&roots))+len(symbols(goal)&keys)/8
        rows.append((score,d.key,dict(path=path,formal=list(d.params),types=d.params,goal=goal)))
    rows.sort(key=lambda r:(-r[0],r[1]))
    return [r[2] for r in rows[:5]]


def sketch(cat,t):
    if not t:
        return None
    goals=clauses(t,'ensures')
    if not goals:
        return None
    qs=positive_scopes(cat,t,'ensures')
    # Select a short, self-contained obligation. Prefer a pointwise goal with local variables.
    sites=[(q,q.formula()) for q in qs if len(q.formula())<=520]
    if not sites:
        sites=[(None,clean(p.txt(n))) for n in goals if len(clean(p.txt(n)))<=520]
    if not sites:
        return None
    def rank(pair):
        q,goal=pair
        return (int(bool(q)),len(symbols(goal)&t.params.keys()),-len(goal))
    q,focus=max(sites,key=rank)
    lemmas=shortlist(cat,t,focus)
    env={**t.params,**(q.bind if q else {})}
    pre=[clean(p.txt(n)) for n in clauses(t,'requires')]
    words=symbols(focus)
    pre=sorted((x for x in pre if len(x)<=350),key=lambda x:(-len(words&symbols(x)),-len(symbols(x)&env.keys()),len(x)))[:3]
    # One visible definition exposes the semantics needed to construct a new expression.
    definitions=[]
    for name in sorted(words):
        ds=[d for d in cat.byname.get(name,()) if not d.library and d.mode=='spec'
            and p.arg(d.node,'body') and (d.module==t.module or re.search(r'\bopen\s+spec',p.header(d)))]
        if len(ds)==1:
            d=ds[0]
            b=clean(p.txt(p.arg(d.node,'body')))
            if len(b)<=260 and not any(k in b for k in ('unimplemented!','uninterp')):
                definitions.append((len(b),d.name+'('+', '.join(d.params)+') = '+b))
    header='Help prove ONE local obligation. Propose at most 3 ordered intermediate facts or listed lemma calls. Verified code is assembled by the engine. Use the given variable names. Reply JSON only: {"steps":[{"fact":"boolean expression"},{"use":0,"args":["expression"]}]} . Expressions only, no blocks, quantifiers, or proof code.'
    lines=[header,'Variables: '+', '.join(k+':'+v for k,v in env.items()),'Goal: '+focus]
    if q and q.antecedent:
        lines.append('In this scope: '+q.antecedent)
    fixed=len('\n'.join(lines))
    if fixed>1350:
        return None
    for x in pre:
        if len('\n'.join(lines))+len(x)<1430:
            lines.append('Given: '+x)
    for _,x in sorted(definitions)[:2]:
        if len('\n'.join(lines))+len(x)<1650:
            lines.append('Definition: '+x)
    used=[]
    for d in lemmas:
        text=f'{len(used)}. '+d['path']+'('+', '.join(d['formal'])+') gives '+d['goal'][:150]
        if len('\n'.join(lines))+len(text)>2100:
            break
        used.append(d)
        lines.append(text)
    return dict(prompt='\n'.join(lines),lemmas=used,goal=focus,bindings=q.bind if q else None,
                premise=q.antecedent if q else None,conclusion=q.conclusion if q else None,
                mode=t.mode,extensional=extensional(t))


def expr(raw):
    if not isinstance(raw,str):
        return None
    x=raw.strip()
    if not x or len(x)>310 or BAN.search(x) or re.search(r'\b\w+\s*!\s*[\[(]',x):
        return None
    # The parser and whole-file verifier also check modes, resolution, types and lexical scope.
    parser=p.rep.syntax()
    tree=parser.parse(('verus! { proof fn probe() { assert(('+x+')); } }').encode()).root_node
    if tree.has_error or any(n.type in ('block','token_tree','unsafe_block') and
          n.parent and n.parent.type not in ('function_item','macro_invocation') for n in p.rep.walk(tree)):
        return None
    return x


def actions(card,answer):
    if not isinstance(answer,dict) or not isinstance(answer.get('steps'),list):
        return []
    ops=[]
    for item in answer['steps'][:3]:
        if not isinstance(item,dict):
            continue
        if set(item)=={'fact'} and (x:=expr(item['fact'])):
            ops.append(('fact',x))
        elif set(item)=={'use','args'} and type(item['use']) is int and 0<=item['use']<len(card['lemmas']):
            d=card['lemmas'][item['use']]
            args=item['args']
            if isinstance(args,list) and len(args)==len(d['formal']) and all(expr(a) for a in args):
                ops.append(('call',d['path']+'('+', '.join(args)+');'))
    return list(dict.fromkeys(ops))


def packages(card,ops):
    if not ops:
        return []
    q=Quant(card['bindings'],card['premise'],card['conclusion'],()) if card['bindings'] is not None else None
    out=[]
    def emit(indices,solver=''):
        lines=[]
        for i in indices:
            kind,x=ops[i]
            lines.append(x if kind=='call' else 'assert(('+x+'))'+solver+';')
        return '\n'.join(lines)
    all_indices=tuple(range(len(ops)))
    choices=[all_indices,*[(i,) for i in all_indices],*combinations(all_indices,2)]
    for idx in dict.fromkeys(choices):
        inner=emit(idx)
        step=introduced(q,inner) if q else inner
        out.append('{\n'+step+'\n}')
    inner=emit(all_indices)
    if not q:
        out.append('{\n'+inner+'\n'+'\n'.join(card['extensional'])+'\n}')
    for test,solver in [(r'<<|>>|(?<!&)&(?!&)|\^',' by (bit_vector)'),(r'\*|/|%',' by (nonlinear_arith)')]:
        if any(kind=='fact' and re.search(test,x) for kind,x in ops):
            inner=emit(all_indices,solver)
            out.append('{\n'+(introduced(q,inner) if q else inner)+'\n}')
    return list(dict.fromkeys(out))[:10]
