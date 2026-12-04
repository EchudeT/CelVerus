"""Infer local induction steps from declared decreases measures and open specifications."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations, product
from pathlib import Path
import re
import subprocess

from blind_system import OUT as AUDIT, masked_project
import path_induction as p
import pivot_search as pivot
from system_contracts import Grounder, NUMERIC, clauses, clean
from system_native import copy_source, load, scratch
import witness_index as w
from witness_native import install


OUT=p.STUDY/'04-results/20261119-016/01-outputs'


def reveal_path(catalog, declaration, target):
    path = catalog.call_owner(declaration, target)
    if not path or not path.startswith('Self::'):
        return path
    owner = declaration.node.parent
    while owner and owner.type not in ('impl_item', 'trait_item'):
        owner = owner.parent
    if not owner or owner.type != 'impl_item':
        return None
    typ = p.txt(p.arg(owner, 'type'))
    trait = p.arg(owner, 'trait')
    if trait:
        typ = f'<{typ} as {p.txt(trait)}>'
    elif not re.fullmatch(r'\w+(?:::\w+)*', typ):
        typ = f'<{typ}>'
    return typ + '::' + declaration.name


def substitute(source, mapping):
    return re.sub(r'(?<![\w.:])\b\w+',lambda m:'('+mapping[m[0]]+')' if m[0] in mapping else m[0],source)


def hypotheses(engine, t):
    """Compute spec-defined state transitions in the lexical scope of the caller."""
    nodes,_,_=engine.seeds(t)
    discovered=defaultdict(set)
    ranks=[]
    reveals=set()
    for clause in clauses(t,'ensures')+clauses(t,'requires'):
        for use in p.rep.walk(clause):
            name,actual=p.call(use)
            d=engine.lookup(t,name) if name else None
            if not d or len(actual)!=len(d.params):
                continue
            body=p.arg(d.node,'body')
            measures=clauses(d,'decreases')
            if not body or len(measures)!=1 or not re.search(rb'\bopen\s+spec\s+fn\b',d.node.text[:body.start_byte-d.node.start_byte]):
                continue
            actual_terms=[engine.normalize(w.term(a),t) for a in actual]
            if any(a not in nodes for a in actual_terms):
                continue
            env=dict(zip(d.params,actual_terms))
            def render(expr):
                return engine.render(w.substitute(engine.term(expr,d),env),t,nodes)
            for sub in p.rep.walk(body):
                fn,args=p.call(sub)
                if not fn or engine.lookup(d,fn) is not d or len(args)!=len(actual_terms):
                    continue
                try:
                    measure=render(measures[0])
                except ValueError:
                    continue
                ranks.append(measure)
                path=reveal_path(engine.cat,d,t)
                if path:
                    reveals.add(path)
                for a,other in zip(actual_terms,args):
                    if len(a)!=1 or a[0] not in t.params or a[0]=='self':
                        continue
                    try:
                        value=render(other)
                    except ValueError:
                        continue
                    if value!=a[0]:
                        discovered[a[0]].add(value)
    return discovered,ranks,sorted(reveals)[:2]


def prepare_target(engine,t):
    measures=clauses(t,'decreases')
    if len(measures)>1:
        return None
    derived,ranks,reveals=hypotheses(engine,t)
    if not measures and not ranks:
        return None
    rank=clean(p.txt(measures[0])) if measures else min(ranks,key=lambda x:(len(x),x))
    if t.params.get(rank,'').startswith('Seq<'):
        rank=rank+'.len()'
    goals=[clean(p.txt(n)) for n in clauses(t,'ensures')]
    if not goals:
        return None
    goal=min(goals,key=len)
    params={k:v for k,v in t.params.items() if k!='self'}
    args=list(params)
    positions={k:i for i,k in enumerate(args)}
    support={}
    for k,ty in params.items():
        updates=set(derived[k])
        # The grammar is shared across declarations; concrete expressions and
        # their projected types come from the current scope.
        if ty.startswith('Seq<'):
            updates.update([k+'.drop_first()',k+'.drop_last()'])
        if engine.aliases.get(ty,ty) in NUMERIC:
            updates.update(f'(({k} {op} 1) as {ty})' for op in ('-','+'))
        if updates:
            support[k]=sorted(updates,key=lambda x:(x not in derived[k],len(x),x))[:3]
    head=p.header(t)
    helper='i036_sync_'+t.name
    if not measures and any(d.name==helper for d in engine.cat.decls if not d.library):
        return None
    if measures:
        helper=t.name
    prefix='self.' if 'self' in t.params else ('Self::' if t.kind else '')
    func=prefix+helper
    if t.generics:
        func+='::<'+', '.join(t.generics)+'>'
    pre=[clean(p.txt(n)) for n in clauses(t,'requires')]
    if any(p.txt(n).strip().startswith(('forall','exists','choose')) for n in clauses(t,'requires')):
        return None
    if not measures:
        match=re.search(r'\bproof\s+fn\s+'+re.escape(t.name)+r'\b',head)
        if not match:
            return None
        helper_header='proof fn '+helper+head[match.end():].rstrip()+'\ndecreases '+rank+','
    unfold=' '.join('reveal_with_fuel('+path+', 2);' for path in reveals)
    def body(steps):
        inner='{\n'+unfold+'\n'+'\n'.join(steps)+'\n}'
        if measures:
            return inner
        return '{\n'+func+'('+', '.join(args)+');\n}\n'+helper_header+'\n'+inner
    families=[]
    for width in (1,2):
        for roles in combinations(support,width):
            moves=[]
            for values in product(*(support[k] for k in roles)):
                mapping=dict(zip(roles,values))
                next_rank=substitute(rank,mapping)
                if next_rank==rank:
                    continue
                guards=[substitute(g,mapping) for g in pre]
                guards.extend(k+'.len() > 0' for k in roles if params[k].startswith('Seq<'))
                guards.extend([f'0 <= (({next_rank}) as int)', f'(({next_rank}) as int) < (({rank}) as int)'])
                recurse=func+'('+', '.join(mapping.get(k,k) for k in args)+');'
                step='if '+' && '.join('('+g+')' for g in dict.fromkeys(guards))+' { '+recurse+' }'
                match_count=sum(v in derived[k] for k,v in mapping.items())
                moves.append((-match_count,len(step),step,values))
            moves=sorted(moves)[:3]
            if not moves:
                continue
            menu=[body([m[2] for m in group]) for size in (1,2) for group in combinations(moves,size)]
            families.append(dict(pivot=','.join(roles),signature=','.join(params[k] for k in roles),
                                 example=', '.join(k+' -> '+v for k,v in zip(roles,moves[0][3])),
                                 menu=menu,weight=-moves[0][0],indices=[positions[k] for k in roles]))
    if not families:
        return None
    grouped=defaultdict(list)
    for family in families:
        grouped[len(family['menu'])].append(family)
    def priority(f):
        return (-f['weight'],len(f['indices']),f['indices'])
    options=max((sorted(group,key=priority)[:3] for group in grouped.values()),
                key=lambda group:(len(group),group[0]['weight'],len(group[0]['menu'])))
    return dict(goal=goal,rank=rank,options=options,helper=not measures)


def prompt(row):
    options=sorted(row['options'],key=lambda o:o['pivot'])
    text=['Which arguments must move together in the induction hypothesis? The engine checks each allowed step.',
          'Reply only {"pivot":NUMBER} or {"abstain":true}.','Goal: '+row['goal'],'Measure: '+row['rank']]
    for i,o in enumerate(options):
        text.append(f'{i}. {o["pivot"]} ({o["signature"]}); e.g. {o["example"]}')
    return '\n'.join(text),options


def prepare():
    with masked_project():
        cat=w.Catalog('cortenmm')
        engine=Grounder(cat)
        rows={m['id']:prepare_target(engine,cat.target_by_pos[m['file'],m['line'],m['name']])
              if not m['external_body'] else None for m in cat.tasks}
    demand=Counter(o['signature'] for row in rows.values() if row for o in row['options'])
    eligible=[k for k,row in rows.items() if row and len(row['options'])>1 and len(prompt(row)[0])<=1000]
    ordered=sorted(eligible,key=lambda k:(-sum(demand[o['signature']] for o in rows[k]['options']),k))
    chosen=[]
    seen=set()
    for k in ordered:
        card=prompt(rows[k])[0]
        if card not in seen:
            chosen.append(k)
            seen.add(card)
        if len(chosen)==12:
            break
    p.rep.dump(OUT/'spaces.json',dict(rows=rows,selected=chosen,eligible=eligible))
    print('induction spaces',sum(map(bool,rows.values())),'of',len(rows),'questions',len(chosen),flush=True)


def verify(previous=()):
    space=load(OUT/'spaces.json')
    meta={m['id']:m for m in w.inventory('cortenmm')}
    jobs=[]
    retained={(r['id'],r['body']):r for r in previous}
    for key,row in space['rows'].items():
        if row:
            opts=row['options'] if key in space['selected'] else row['options'][:1]
            jobs.extend((key,body,row['helper']) for body in sorted({b for o in opts for b in o['menu']}))
    def run(job):
        key,body,helper=job
        if (key,body) in retained:
            return retained[key,body]
        task=meta[key]
        with scratch() as td:
            root=Path(td)
            copy_source(root)
            install(root,p.SRC,{key:body},meta)
            try:
                native=p.verify(root,task['file'],task['name'],timeout=35)
            except subprocess.TimeoutExpired:
                native=dict(verified=False,summary='timeout')
        match=re.search(r'(\d+) verified',native['summary'])
        if native['verified'] and (not match or int(match[1]) < 1+int(helper)):
            raise ValueError('Native result skipped the generated helper')
        return dict(id=key,body=body,line=body,native=native)
    with ThreadPoolExecutor(max_workers=4) as pool:
        checks=list(pool.map(run,jobs))
    p.rep.dump(OUT/'checks.json',checks)
    print('native packages',len(checks),'passes',sum(r['native']['verified'] for r in checks),flush=True)


def repair():
    previous=load(OUT/'checks.json')
    old_space=load(OUT/'spaces.json')
    prepare()
    space=load(OUT/'spaces.json')
    if old_space['selected']!=space['selected']:
        raise ValueError('Model cohort changed during renderer correction')
    for record in load(OUT/'responses.json'):
        key=record['id']
        question,opts=prompt(space['rows'][key])
        old_order=[o['pivot'] for o in prompt(old_space['rows'][key])[1]]
        if question!=record['prompt'] or old_order!=[o['pivot'] for o in opts]:
            raise ValueError('Cannot reuse a model response for an altered question')
    verify(previous)
    checked=load(OUT/'checks.json')
    before={(r['id'],r['body']) for r in previous}
    after={(r['id'],r['body']) for r in checked}
    p.rep.dump(OUT/'renderer-replay.json',dict(unchanged=len(before & after),removed=len(before-after),
               checked_new=len(after-before),reused_responses=len(space['selected'])))


def score():
    baseline=load(AUDIT/'audit-bodies.json')
    baseline.update(load(AUDIT/'results.json')['static']['added'])
    baseline.update(load(p.STUDY/'04-results/20261119-015/01-outputs/results.json')['static']['added'])
    pivot.score(OUT,baseline)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('phase',choices=['prepare','ask','verify','repair','score'])
    phase=parser.parse_args().phase
    p.rep.environment()
    {'prepare':prepare,'ask':lambda:pivot.ask(OUT,prompt),'verify':verify,'repair':repair,'score':score}[phase]()
