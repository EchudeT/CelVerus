"""A scoped choice of a shared specification symbol, with finite certificate enumeration."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations
import json
from pathlib import Path
import re
import subprocess

from blind_system import OUT, masked_project
from study_runtime import model_api
import path_induction as p
from system_contracts import Grounder, clauses, clean
from system_native import copy_source, load, screen_file, scratch
from witness_index import Catalog
from witness_native import install, trial

api = model_api()


def signatures(engine, decl, clause):
    symbols = set()
    for node in p.rep.walk(clause):
        name, _ = p.call(node)
        if not name:
            continue
        if name.startswith('self.'):
            name = 'Self::' + name[5:]
        spec = engine.lookup(decl, name)
        if spec is not None:
            symbols.add(spec.key)
    return symbols


def facts(engine, decl, kind):
    return [(clean(p.txt(node)), signatures(engine, decl, node)) for node in clauses(decl, kind)]


def union(rows):
    return set().union(*(symbols for _, symbols in rows))


def broadcast_interface(engine):
    laws = {}
    for d in engine.cat.rules:
        body = p.arg(d.node, 'body')
        head = d.node.text[:body.start_byte-d.node.start_byte] if body else d.node.text
        if not d.library and re.search(rb'\bbroadcast\s+proof\s+fn\b', head):
            consequences = facts(engine, d, 'ensures')
            laws[d] = (consequences, union(consequences) | union(facts(engine, d, 'requires')))
    return laws


def compact(fragment):
    return ' '.join(fragment.replace('Self::','').replace('#[trigger]', '').split())


def options(engine, target, laws):
    premise = facts(engine, target, 'requires')
    goals = facts(engine, target, 'ensures')
    given = union(premise)
    visible = {}
    for law, (post, symbols) in laws.items():
        path = engine.cat.call_owner(law, target)
        if path:
            if path.startswith('Self::'):
                path = law.owner + path[4:]
            visible[law] = (path, post, symbols)
    choices = []
    for goal, heads in goals:
        if not heads or len(compact(goal)) > 240:
            continue
        regions = {}
        for pivot in set().union(*(s for _, _, s in visible.values())):
            neighbors = [(law, path, post, syms) for law,(path,post,syms) in visible.items() if pivot in syms]
            bridges = [(law,path) for law,path,post,syms in neighbors if (heads - {pivot}) & syms]
            if not bridges:
                continue
            ranked = sorted(neighbors, key=lambda x:(-len((heads-{pivot}) & x[3]),
                            -len(given & x[3]), -len(heads & union(x[2])), x[0].key))[:3]
            paths = [x[1] for x in ranked]
            menu = sorted({'broadcast use {'+', '.join(sorted(group))+'};'
                           for size in (1,2) for group in combinations(paths, size)})
            evidence = [(len(text), compact(text)) for _,_,post,_ in ranked for text,symbols in post
                        if pivot in symbols and len(compact(text)) <= 128]
            if not evidence:
                continue
            score = max(2*len(heads & syms)+len(given & syms) for _,_,_,syms in ranked)
            key = tuple(menu)
            row = dict(pivot=pivot, menu=menu, witness=min(evidence)[1], score=score, declarations=paths)
            if key not in regions or (-score,pivot)<(-regions[key]['score'],regions[key]['pivot']):
                regions[key] = row
        if regions:
            opts = sorted(regions.values(), key=lambda row:(-row['score'],row['pivot']))[:3]
            support = set().union(*(set(o['menu']) for o in opts))
            choices.append((len(opts),len(support),-len(goal),goal,opts))
    if not choices:
        return None
    _,_,_,goal,opts = max(choices, key=lambda row:row[:4])
    relevant = {o['pivot'] for o in opts}
    pre = sorted(((-len(s & relevant),len(text),compact(text)) for text,s in premise
                  if s & relevant and len(compact(text)) <= 128))
    return dict(goal=compact(goal), given=pre[0][2] if pre else '', options=opts)


def prompt(row):
    opts = sorted(row['options'],key=lambda o:o['pivot'])
    lines = ['Choose the intermediate relation most useful for the goal. The engine tries all admitted one- and two-law packages.',
             'Reply only {"pivot":NUMBER} or {"abstain":true}.', 'Goal: '+row['goal']]
    if row['given']:
        lines.append('Given: '+row['given'])
    for index, option in enumerate(opts):
        lines.append(f'{index}. {option["pivot"].split("::")[-1]} | {option["witness"]}')
    return '\n'.join(lines), opts


def prepare():
    with masked_project() as masking:
        engine = Grounder(Catalog('cortenmm'))
        laws = broadcast_interface(engine)
        rows = {}
        for task in engine.cat.tasks:
            target = engine.cat.target_by_pos[task['file'],task['line'],task['name']]
            rows[task['id']] = options(engine, target, laws)
        total = len(rows)
    shared = Counter(o['pivot'] for row in rows.values() if row for o in row['options'])
    eligible = [k for k,row in rows.items() if row and len(row['options'])>=2 and len(prompt(row)[0])<=1100]
    # Budget across the repository: prefer pivots with demand at several clients,
    # and avoid paying twice for an identical local question and contract snippets.
    ranking = sorted(eligible, key=lambda k:(-sum(shared[o['pivot']] for o in rows[k]['options']),
                     -len(rows[k]['options']), k))
    chosen = []
    seen = set()
    for k in ranking:
        question,_ = prompt(rows[k])
        if question not in seen:
            chosen.append(k)
            seen.add(question)
        if len(chosen)==8:
            break
    p.rep.dump(OUT/'spaces.json',dict(rows=rows,selected=chosen,eligible=eligible,
               laws=len(laws),masking=masking,scanned=total))
    print('spaces',total,'nonempty',sum(bool(row) for row in rows.values()),
          'ambiguous',len(eligible),'selected',len(chosen),flush=True)


def query(k, row, present=prompt):
    question, ordered = present(row)
    fallback = row['options'][0]['pivot']
    result = dict(id=k, prompt=question, chosen=fallback, status='unavailable')
    try:
        answer = api.call('glm-5-turbo',[dict(role='user',content=question)],768,'low',60)
    except Exception as exc:
        status = re.search(r'HTTP (\d+)',str(exc))
        result.update(error=type(exc).__name__,http=status[1] if status else None)
        return result
    result.update(answer=answer)
    if answer['returned_model']!='glm-5-turbo' or answer['status']!='completed':
        result['status']='incomplete'
        return result
    try:
        choice = json.loads(answer['text'].strip())
    except ValueError:
        choice = None
    if choice == {'abstain':True}:
        result['status']='abstain'
    elif isinstance(choice,dict) and set(choice)=={'pivot'} and type(choice['pivot']) is int and 0<=choice['pivot']<len(ordered):
        result.update(chosen=ordered[choice['pivot']]['pivot'],status='valid')
    else:
        result['status']='invalid'
    return result


def ask(directory=OUT, present=prompt):
    space = load(directory/'spaces.json')
    with ThreadPoolExecutor(max_workers=2) as pool:
        records = list(pool.map(lambda k:query(k,space['rows'][k],present),space['selected']))
    p.rep.dump(directory/'responses.json',records)
    print('model',dict(Counter(r['status'] for r in records)),flush=True)


def collect(directory=OUT):
    space=load(directory/'spaces.json')
    cat=Catalog('cortenmm')
    meta={m['id']:m for m in cat.tasks}
    groups=defaultdict(list)
    candidates={}
    menus={}
    for key,row in space['rows'].items():
        if not row:
            continue
        options=row['options'] if key in space['selected'] else row['options'][:1]
        lines=sorted({line for o in options for line in o['menu']})
        candidates[key]=[dict(line=line) for line in lines]
        menus[key]={(i,):str(i) for i in range(len(lines))}
        groups[meta[key]['file']].append(key)
    def screen(file):
        picks, native=screen_file(file,groups[file],cat,meta,candidates,menus=menus)
        print('screen',file,native.get('summary'),flush=True)
        return picks,native
    screens={}
    jobs=[]
    with ThreadPoolExecutor(max_workers=3) as pool:
        for file,(picks,result) in zip(groups,pool.map(screen,groups)):
            screens[file]=result
            for k,indices in picks.items():
                jobs.extend((k,candidates[k][index]['line']) for index, in indices)
    p.rep.dump(directory/'screens.json',screens)
    def verify(job):
        key,line=job
        m=meta[key]
        body='{\n'+line+'\n}'
        with scratch() as directory:
            work=Path(directory)
            copy_source(work)
            install(work,p.SRC,{key:body},meta)
            try:
                native=p.verify(work,m['file'],m['name'])
            except subprocess.TimeoutExpired:
                native=dict(verified=False,summary='timeout')
        return dict(id=key,line=line,body=body,native=native)
    with ThreadPoolExecutor(max_workers=4) as pool:
        results=list(pool.map(verify,jobs))
    p.rep.dump(directory/'checks.json',results)
    print('packages',sum(map(len,candidates.values())),'original-name checks',len(jobs),flush=True)


def score(directory=OUT,baseline=None):
    space=load(directory/'spaces.json')
    answers={r['id']:r for r in load(directory/'responses.json')}
    checks=load(directory/'checks.json')
    if baseline is None:
        baseline=load(OUT/'audit-bodies.json')
    meta={m['id']:m for m in Catalog('cortenmm').tasks}
    verified=defaultdict(dict)
    for record in checks:
        if record['native']['verified']:
            verified[record['id']][record['line']]=record['body']
    results={}
    cache={}
    def native(edits):
        tag=tuple(sorted(edits.items()))
        if tag not in cache:
            cache[tag]=trial('cortenmm',{**baseline,**edits},meta)[0]
        return cache[tag]
    for arm in ('static','model','displayed_union'):
        options_by_key={}
        individual=[]
        for key,row in space['rows'].items():
            if not row:
                continue
            opts=row['options'][:1]
            if key in answers and arm=='model':
                opts=[o for o in row['options'] if o['pivot']==answers[key]['chosen']]
            elif key in answers and arm=='displayed_union':
                opts=row['options']
            lines=sorted({line for o in opts for line in o['menu'] if line in verified[key]}, key=lambda s:(len(s),s))
            if lines:
                individual.append(key)
                if key not in baseline:
                    options_by_key[key]=[verified[key][line] for line in lines]
        edits={k:bodies[0] for k,bodies in options_by_key.items()}
        first=native(edits)
        if not first['verified']:
            edits={}
            for k,bodies in sorted(options_by_key.items()):
                for body in bodies:
                    if native({**edits,k:body})['verified']:
                        edits[k]=body
                        break
        final=native(edits)
        if not final['verified']:
            raise ValueError('Portfolio certification failed')
        results[arm]=dict(independent=individual,added=edits,first=first,native=final,
                          count=len(baseline)+len(edits))
        print(arm,results[arm]['count'],final['summary'],flush=True)
    p.rep.dump(directory/'results.json',results)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('phase',choices=['prepare','ask','verify','score'])
    phase=parser.parse_args().phase
    p.rep.environment()
    {'prepare':prepare,'ask':ask,'verify':collect,'score':score}[phase]()
