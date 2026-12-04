"""Join simultaneous successor arguments from visible recursive specifications."""
from itertools import combinations, product
import argparse
import re

from blind_system import masked_project
import induction_space as induction
import path_induction as p
import pivot_search as pivot
from system_contracts import Grounder, clauses, clean
from system_native import load
import witness_index as w

OUT = p.STUDY/'04-results/20261119-018/01-outputs'


def instantiate(engine, declaration, node, env):
    pattern = engine.normalize(w.term(node, env), declaration)
    return w.substitute(pattern, env)


def local_recursive_steps(engine, d, target, initial):
    """Execute lexical lets along a branch and keep all actuals from the same call."""
    body = p.arg(d.node, 'body')
    env = dict(zip(d.params, initial))
    steps = []
    def walk(node, scope, guards):
        if node.type in ('closure_expression','quantifier_expression','match_expression','loop_expression'):
            return
        if node.type == 'block':
            local = dict(scope)
            for expr in node.named_children:
                if expr.type == 'declaration_with_attrs':
                    expr = next((c for c in expr.named_children if c.type=='let_declaration'),expr)
                if expr.type == 'let_declaration':
                    pat, value = p.arg(expr,'pattern'), p.arg(expr,'value')
                    if not pat or pat.type != 'identifier' or not value:
                        break
                    walk(value, local, guards)
                    local[p.txt(pat)] = instantiate(engine, d, value, local)
                else:
                    walk(expr, local, guards)
            return
        if node.type == 'if_expression':
            cond = instantiate(engine,d,p.arg(node,'condition'),scope)
            walk(p.arg(node,'consequence'),dict(scope),[*guards,cond])
            other = p.arg(node,'alternative')
            if other:
                walk(other,dict(scope),[*guards,('!', cond)])
            return
        name, args = p.call(node)
        if name and engine.lookup(d,name) is d and len(args) == len(initial):
            nxt = tuple(instantiate(engine,d,a,scope) for a in args)
            if nxt != initial:
                moves = {}
                for old,new in zip(initial,nxt):
                    if old != new:
                        if len(old)!=1 or old[0] not in target.params or old[0]=='self':
                            return
                        var = old[0]
                        if var in moves and moves[var] != new:
                            return
                        moves[var] = new
                steps.append(dict(before=initial, after=nxt, moves=moves, guards=guards))
            return
        for child in node.named_children:
            walk(child,scope,guards)
    walk(body, env, [])
    return steps


def update(term, moves):
    if len(term)==1 and term[0] in moves:
        return moves[term[0]]
    return (term[0], *(update(t,moves) for t in term[1:]))


def target_space(engine,t):
    cat=engine.cat
    goals=clauses(t,'ensures')
    req=clauses(t,'requires')
    measures=clauses(t,'decreases')
    if not goals or len(measures)>1 or any(
            n.type in w.QUANT for clause in req for n in p.rep.walk(clause)):
        return None
    nodes,_,_=engine.seeds(t)
    def render(term):
        return engine.render(term,t,nodes)
    sites=[]
    for clause in goals+req:
        for expr in p.rep.walk(clause):
            fn,args=p.call(expr)
            d=engine.lookup(t,fn) if fn else None
            if not d or len(d.params)!=len(args) or d.mode!='spec':
                continue
            body=p.arg(d.node,'body')
            ranks=clauses(d,'decreases')
            if not body or len(ranks)!=1:
                continue
            header=d.node.text[:body.start_byte-d.node.start_byte]
            if d.module!=t.module and not re.search(rb'\bopen\s+spec\s+fn\b',header):
                continue
            initial=tuple(engine.normalize(w.term(a),t) for a in args)
            reveal=induction.reveal_path(cat,d,t)
            if not reveal or any(s['d'] is d and s['before']==initial for s in sites):
                continue
            env=dict(zip(d.params,initial))
            rank=instantiate(engine,d,ranks[0],env)
            steps=local_recursive_steps(engine,d,t,initial)
            if steps:
                sites.append(dict(d=d, before=initial, steps=steps[:3], rank=rank, reveal=reveal,
                                  example=clean(p.txt(expr))))
    if not sites:
        return None
    params=[k for k in t.params if k!='self']
    helper=t.name if measures else 'i036_transition_'+t.name
    if not measures and any(d.name==helper for d in cat.decls if not d.library):
        return None
    call=('self.' if 'self' in t.params else 'Self::' if t.kind else '')+helper
    if t.generics:
        call+='::<'+', '.join(t.generics)+'>'
    conditions=[clean(p.txt(n)) for n in req]
    options=[]
    sites=sites[:6]
    for width in (1,2):
        for group in combinations(sites,width):
            menu={}
            for steps in product(*(site['steps'] for site in group)):
                moves={k:v for step in steps for k,v in step['moves'].items()}
                if any(tuple(update(term,moves) for term in step['before'])!=step['after'] for step in steps):
                    continue
                rank=engine.normalize(w.term(measures[0]),t) if measures else group[0]['rank']
                if len(rank)==1 and t.params.get(rank[0],'').startswith('Seq<'):
                    rank=('.len',rank)
                descent=update(rank,moves)
                if descent==rank:
                    continue
                try:
                    mapping={k:render(v) for k,v in moves.items()}
                    old,new=render(rank),render(descent)
                    guards=[render(g) for step in steps for g in step['guards']]
                except ValueError:
                    continue
                next_req=[induction.substitute(c,mapping) for c in conditions]
                limits=[f'0 <= (({new}) as int)',f'(({new}) as int) < (({old}) as int)']
                recurse=call+'('+', '.join(mapping.get(k,k) for k in params)+');'
                unfolds=' '.join('reveal_with_fuel('+v+', 2);' for v in sorted({s['reveal'] for s in group}))
                for cond in (next_req+limits,guards+next_req+limits):
                    guard=' && '.join('('+g+')' for g in dict.fromkeys(cond))
                    inner='{\n'+unfolds+'\nif '+guard+' { '+recurse+' }\n}'
                    if measures:
                        body=inner
                    else:
                        head=p.header(t)
                        declaration=re.search(r'\bproof\s+fn\s+'+re.escape(t.name)+r'\b',head)
                        if not declaration:
                            continue
                        body='{\n'+call+'('+', '.join(params)+');\n}\nproof fn '+helper+head[declaration.end():].rstrip()+'\ndecreases '+old+',\n'+inner
                    menu[body]=len(mapping)
            if menu:
                label=' & '.join(s['example'] for s in group)
                options.append(dict(pivot=label, menu=sorted(menu,key=lambda b:(len(b),b))[:12],
                                    roles=max(menu.values()), width=width))
    distinct={}
    for opt in sorted(options,key=lambda o:(-o['width'],-o['roles'],len(o['pivot']),o['pivot'])):
        distinct.setdefault(tuple(sorted(opt['menu'])),opt)
    if not distinct:
        return None
    return dict(goal=clean(p.txt(min(goals,key=lambda n:len(n.text)))),options=list(distinct.values())[:3],
                helper=not measures)


def prompt(row):
    ordered=sorted(row['options'],key=lambda o:o['pivot'])
    text=['Which spec occurrence(s) should take the same recursive step to prove this goal?',
          'Choose one group. Reply only {"pivot":NUMBER} or {"abstain":true}.','Goal: '+row['goal']]
    text.extend(f"{i}. {opt['pivot']}" for i,opt in enumerate(ordered))
    return '\n'.join(text),ordered


def prepare():
    with masked_project() as masking:
        cat=w.Catalog('cortenmm')
        engine=Grounder(cat)
        rows={m['id']:target_space(engine,cat.target_by_pos[m['file'],m['line'],m['name']])
              if not m['external_body'] else None for m in cat.tasks}
    eligible=[k for k,row in rows.items() if row and len(row['options'])>1 and len(prompt(row)[0])<=800]
    order=sorted(eligible,key=lambda k:(-len(rows[k]['options']),len(prompt(rows[k])[0]),k))
    selected=[]
    seen=set()
    for k in order:
        card=prompt(rows[k])[0]
        if card not in seen:
            selected.append(k)
            seen.add(card)
        if len(selected)==8:
            break
    p.rep.dump(OUT/'spaces.json',dict(rows=rows,eligible=eligible,selected=selected,masking=masking))
    print('spaces',sum(map(bool,rows.values())),'queries',len(selected),flush=True)


def verify():
    # This checker validates generated helpers and enumerates every displayed branch for comparison.
    from unittest.mock import patch
    with patch.object(induction,'OUT',OUT):
        induction.verify()


def score():
    incoming=load(p.STUDY/'04-results/20261119-017/01-outputs/bodies.json')
    pivot.score(OUT,incoming)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('phase',choices=['prepare','ask','verify','score'])
    args=parser.parse_args()
    p.rep.environment()
    {'prepare':prepare,'ask':lambda:pivot.ask(OUT,prompt),'verify':verify,'score':score}[args.phase]()
