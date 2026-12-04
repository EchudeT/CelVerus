"""Expose one missing producer-consumer fact; enumerate its finite natural join."""
import argparse
from collections import Counter, defaultdict
from itertools import product
import re

from blind_system import OUT as PREVIOUS, masked_project
import path_induction as p
import pivot_search as pivot
from system_contracts import Grounder, atoms, clauses, clean
from system_native import filter_types, load
import witness_index as w


OUT = p.STUDY / '04-results/20261119-015/01-outputs'


def canonical(fact):
    op, *parts = fact
    parts = [canonical(x) for x in parts]
    if len(parts) == 2:
        if op in ('>', '>='):
            op = {'>':'<', '>=':'<='}[op]
            parts.reverse()
        elif op in ('==', '!='):
            parts.sort()
    return (op, *parts)


def constructors(term):
    return {t[0] for t in w.walkterm(term) if t[0].startswith(('fn:', '.', 'field:'))}


def ground_facts(forms, environment):
    result = set()
    for formula in forms:
        for atom in atoms(w.substitute(formula, environment)):
            if atom[0] in ('&&','==>','||') or any(t[0].startswith(('$','opaque:')) for t in w.walkterm(atom)):
                continue
            result.add(canonical(atom))
    return result


def shape(term, parameters):
    bindings = {}
    def visit(t):
        if len(t)==1 and t[0] in parameters:
            return (bindings.setdefault(t[0],f'v{len(bindings)}:{parameters[t[0]]}'),)
        return (t[0], *(visit(x) for x in t[1:]))
    return w.show(visit(term))


def pretty(t):
    return re.sub(r'(?:crate::)?(?:\w+::)+(?=\w+\()', '', w.show(t))


def local_problem(engine, forms, task):
    scope=engine.cat.target_by_pos[task['file'],task['line'],task['name']]
    nodes,anchors,facts=engine.seeds(scope)
    by_render={v:k for k,v in nodes.items()}
    goals=[(clean(p.txt(n)), canonical(engine.normalize(w.term(n),scope))) for n in clauses(scope,'ensures')]
    known={canonical(a) for n in clauses(scope,'requires') for a in atoms(engine.normalize(w.term(n),scope))}
    ranked=[]
    for rule in engine.rules:
        ranked.extend((call,rule) for call in engine.matches(scope,rule,nodes,anchors,facts,per_rule=8))
    ranked.sort(key=lambda entry:(-entry[0]['score'],entry[0]['line']))
    callers={}
    facts_by_line={}
    for call,rule in ranked:
        line=call['line']
        if line in callers:
            continue
        env={formal:by_render[actual] for formal,actual in call['actual'].items()}
        required,ensured=forms[rule]
        callers[line]=call
        facts_by_line[line]=(ground_facts(required,env),ground_facts(ensured,env))
        if len(callers)==96:
            break
    return dict(goals=goals,known=known,params=scope.params,calls=callers,facts=facts_by_line,
                total=len(ranked),prereqs=[clean(p.txt(n)) for n in clauses(scope,'requires')])


def spaces(problem, valid):
    calls=problem['calls']
    producers=defaultdict(list)
    for line in valid:
        for fact in problem['facts'][line][1]-problem['known']:
            if constructors(fact):
                producers[fact].append(line)
    best=None
    bound_count=0
    for goal,formula in problem['goals']:
        if len(goal)>240:
            continue
        goal_heads=constructors(formula)
        if not goal_heads:
            continue
        buckets=defaultdict(lambda:defaultdict(list))
        def priority(line):
            return (-calls[line]['score'],line)
        for right in valid:
            pre,post=problem['facts'][right]
            if not any(constructors(f)&goal_heads for f in post):
                continue
            for fact in pre & producers.keys():
                buckets[shape(fact,problem['params'])][fact].append(right)
        choices={}
        for name, assignments in buckets.items():
            fibers=[]
            for fact,rights in assignments.items():
                lefts=sorted(producers[fact],key=priority)[:2]
                rights=sorted(rights,key=priority)[:2]
                pairs=[(a,b) for a,b in product(lefts,rights) if calls[a]['rule']!=calls[b]['rule']]
                if pairs:
                    quality=max(calls[a]['score']+calls[b]['score'] for a,b in pairs)
                    fibers.append((quality,fact,pairs))
            fibers.sort(key=lambda entry:(-entry[0],entry[1]))
            fibers=fibers[:2]
            if not fibers:
                continue
            menu=sorted({a+' '+b for _,_,pairs in fibers for a,b in pairs})
            evidence=[pretty(f) for _,f,_ in fibers]
            if any(len(x)>135 for x in evidence):
                continue
            bound_count+=len(menu)
            record=dict(pivot=name,menu=menu,examples=evidence,score=fibers[0][0])
            key=tuple(menu)
            if key not in choices or (-record['score'],name)<(-choices[key]['score'],choices[key]['pivot']):
                choices[key]=record
        if not choices:
            continue
        by_size=defaultdict(list)
        for option in choices.values():
            by_size[len(option['menu'])].append(option)
        groups=[]
        for size, group in by_size.items():
            top=sorted(group,key=lambda item:(-item['score'],item['pivot']))[:3]
            groups.append(((len(top),top[0]['score'],size),top))
        quality,options=max(groups,key=lambda item:item[0])
        key=(*quality,-len(goal),goal)
        if best is None or key>best[0]:
            given=next((clause for clause in sorted(problem['prereqs'],key=lambda s:(len(s),s))
                        if len(clause)<=130 and any(clause_token in goal for clause_token in re.findall(r'\b\w{3,}\b',clause))), '')
            best=(key,dict(goal=goal,given=given,options=options))
    return best[1] if best else None, bound_count


def prompt(row):
    options=sorted(row['options'],key=lambda option:option['pivot'])
    text=['Which intermediate fact lets one contract establish what the next needs for the goal?',
          'Choose one family. The engine tries all its concrete pairs. Reply only {"pivot":NUMBER} or {"abstain":true}.',
          'Goal: '+row['goal']]
    if row['given']:
        text.append('Given: '+row['given'])
    for i,option in enumerate(options):
        text.append(str(i)+'. '+' or '.join(option['examples']))
    return '\n'.join(text),options


def prepare():
    with masked_project():
        cat=w.Catalog('cortenmm')
        engine=Grounder(cat)
        forms={d:tuple([engine.term(n,d) for n in clauses(d,kind)] for kind in ('requires','ensures'))
               for d in engine.rules}
        meta={m['id']:m for m in cat.tasks}
        problems={k:local_problem(engine,forms,m) for k,m in meta.items()}
    calls={k:[dict(line=line) for line in problem['calls']] for k,problem in problems.items()}
    typed=filter_types(calls,meta,audit_path=OUT/'types.json')
    table={}
    counts={}
    for k,problem in problems.items():
        valid=[c['line'] for c in typed[k]]
        row,joins=spaces(problem,valid)
        table[k]=row
        counts[k]=dict(bindings=problem['total'],kept=len(calls[k]),typed=len(valid),join_packages=joins)
    demand=Counter(option['pivot'] for row in table.values() if row for option in row['options'])
    eligible=[k for k,row in table.items() if row and len(row['options'])>=2 and len(prompt(row)[0])<=1000]
    ordered=sorted(eligible,key=lambda k:(-sum(demand[o['pivot']] for o in table[k]['options']),k))
    selected=[]
    seen=set()
    for k in ordered:
        card=prompt(table[k])[0]
        if card not in seen:
            selected.append(k)
            seen.add(card)
        if len(selected)==12:
            break
    p.rep.dump(OUT/'spaces.json',dict(rows=table,selected=selected,eligible=eligible,counts=counts))
    print('scanned',len(meta),'nonempty',sum(map(bool,table.values())),'selected',len(selected),flush=True)


def score():
    base=load(PREVIOUS/'audit-bodies.json')
    base.update(load(PREVIOUS/'results.json')['static']['added'])
    pivot.score(OUT,base)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('phase',choices=['prepare','ask','verify','score'])
    args=parser.parse_args()
    p.rep.environment()
    {'prepare':prepare,'ask':lambda:pivot.ask(OUT,prompt),'verify':lambda:pivot.collect(OUT),'score':score}[args.phase]()
