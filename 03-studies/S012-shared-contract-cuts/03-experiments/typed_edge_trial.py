"""Check a batch of independent contract edges in the target scope before spending SMT checks."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import time

import call_edge_trial as trial
import call_edge_evidence as evidence
import system_native

search, crate, sc, base = trial.search, trial.crate, trial.sc, trial.base
RUN = trial.panel.RUN.parent / '20261121-001'
OUT = RUN / '01-outputs'


def audit_pairs(meta, portfolio):
    """Generate stage memberships blind, then intersect with independently observed name pairs."""
    generated = {}
    with sc.masked_project() as mask:
        engine = search.Interfaces(sc.Catalog('cortenmm', tasks=list(meta.values())))
        for k, row in meta.items():
            if k in portfolio:
                continue
            target = engine.cat.target_by_pos[row['file'], row['line'], row['name']]
            local = search.Local(engine, target)
            producers = local.producers()
            matches = set()
            for call, _ in producers:
                for fact in call.post:
                    if fact in local.known or search.w.weight(fact)>45:
                        continue
                    for rule, premise in engine.consumers.get(fact[0], ()):
                        if rule not in local.visible or call.rule is rule:
                            continue
                        binding = search.concrete_match(premise, fact)
                        if binding is not None and (binding or not rule.params):
                            matches.add((call.rule.name, rule.name))
            edges = local.edges()
            groups = {}
            for first, second, fact in edges:
                groups.setdefault(fact, []).append((first.rule.name, second.rule.name))
            generated[k] = dict(visible={d.name for d in local.visible}, producer={c.rule.name for c,_ in producers},
                                match=matches, ranked={(a.rule.name,b.rule.name) for a,b,_ in edges},
                                menu={q for group in list(groups.values())[:8] for q in group[:12]})
    observed = base.read(evidence.OUT/'reference-interventions.json')
    rows = []
    for row in observed['rows']:
        stages = generated[row['target']]
        for check in row['checks']:
            for consumer in check['consumer_errors']:
                pair = (check['removed'],consumer)
                rows.append(dict(target=row['target'], first=pair[0], second=pair[1],
                                 both_visible=all(name in stages['visible'] for name in pair),
                                 producer=pair[0] in stages['producer'],
                                 **{s:pair in stages[s] for s in ('match','ranked','menu')}))
    base.dump(OUT/'pair-recall.json', dict(mask=dict(mask), targets=len(generated), rows=rows))


def frontend(root, k, portfolio, meta, graph, remaining):
    groups = [list(g) for g in graph['groups']]
    history = []
    for _ in range(4):
        edges = list(dict.fromkeys(e for group in groups for e in group))
        if not edges or remaining() < 1:
            break
        # Each generated block occupies exactly one source line. Preserve the target's return witness.
        code = [' '.join(a.guarded(b.guarded()).splitlines()) for a,b in edges]
        body = search.factors.restore(graph['space'], '\n'.join(code))
        spans = crate.install(root, sc.p.SRC, {**portfolio, k:body}, meta)
        file = meta[k]['file']
        end = next(end for _,end,target in spans[file] if target==k)
        first_line = end-body.count('\n')+1
        try:
            status, errors = system_native.type_check(root, timeout=max(.1,min(25,remaining())))
        except subprocess.TimeoutExpired:
            history.append(dict(edges=len(edges), status='timeout'))
            break
        rejected = {line-first_line for _,locations in errors for path,line in locations
                    if file==path and 0<=line-first_line<len(edges)}
        history.append(dict(edges=len(edges), exit=status, removed=len(rejected),
                            messages=list(dict.fromkeys(msg for msg,_ in errors))[:6]))
        if status==0:
            return dict(graph, groups=[g for g in groups if g], question=None), history
        if not rejected:
            break
        bad = {edges[i] for i in rejected}
        groups = [[e for e in group if e not in bad] for group in groups]
    return None, history


def main(scan=trial.scan, output=OUT):
    sc.p.rep.environment()
    meta = {r['id']:r for r in sc.inventory('cortenmm')}
    portfolio = crate.initial_bodies()
    spaces, _, mask = scan(meta, portfolio)
    def run(k):
        dest = output/'local'/(base.digest(k)[:20]+'.json')
        if dest.exists():
            return base.read(dest)
        graph, setup = spaces[k]
        start = time.monotonic()
        def remaining():
            return 160-setup-(time.monotonic()-start)
        record = dict(task=k, eligible=bool(graph), accepted=False, frontend=[], checks=[])
        if graph:
            with sc.scratch() as folder:
                root = Path(folder)
                sc.copy_source(root)
                typed, history = frontend(root,k,portfolio,meta,graph,remaining)
                record.update(frontend=history, typed=bool(typed))
                if typed:
                    def check(body, sec):
                        tick = time.monotonic()
                        crate.install(root, sc.p.SRC, {**portfolio,k:body}, meta)
                        try:
                            result = sc.p.verify(root,meta[k]['file'],meta[k]['name'],
                                                 timeout=max(.1,sec-(time.monotonic()-tick)))
                        except subprocess.TimeoutExpired:
                            result = dict(verified=False,summary='timeout',errors=[])
                        return dict(accepted=result['verified'], summary=result['summary'],
                                    messages=list(dict.fromkeys(e['message'] for e in result['errors']))[:4])
                    result = trial.solve(typed,160-remaining(),160,check,cap=8-len(history))
                    record.update(result)
        record['seconds'] = 160-remaining()
        base.dump(dest,record)
        return record
    with ThreadPoolExecutor(max_workers=2) as pool:
        records = list(pool.map(run,spaces))
    added, attempts = {}, []
    for row in records:
        if row['accepted']:
            k = row['task']
            body = row['program']['body']
            native,_ = sc.trial('cortenmm',{**portfolio,**added,k:body},meta)
            attempts.append(dict(task=k,result=native))
            if native['verified']:
                added[k] = body
    final,_ = sc.trial('cortenmm',{**portfolio,**added},meta)
    if not final['verified']:
        raise RuntimeError(str(final))
    base.dump(output/'joint.json',dict(mask=mask,n=len(meta),incoming=len(portfolio),eligible=sum(r['eligible'] for r in records),
              typed=sum(bool(r.get('typed')) for r in records),frontend=sum(len(r['frontend']) for r in records),
              checks=sum(len(r['checks']) for r in records),simultaneous=len(portfolio)+len(added),
              attempts=attempts,added=added,final=final))


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action',choices=('recall','search'))
    if parser.parse_args().action=='recall':
        audit_pairs({r['id']:r for r in sc.inventory('cortenmm')},crate.initial_bodies())
    else:
        main()
