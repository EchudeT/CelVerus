"""Enumerate grounded local proof routes, then check the assembled original function."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import partial
from pathlib import Path
import subprocess
import time

import inverse_bindings as binding
import observable_trial as parent

old, sc, read, dump = parent.old, parent.sc, parent.read, parent.dump
kernel, shape = old.solver, old.shape
OUT = sc.p.STUDY / '04-results/20261120-016/01-outputs'


def default_routes(cat, target, space):
    return partial(binding.derivations, binding.Contracts(cat, target))


def search(cat, target, space, bank, check, limit, charged, check_cap, route_factory=default_routes):
    started = time.monotonic()
    routes = route_factory(cat, target, space)
    answers = old.replies(space, bank)
    factors = space['factors']
    receipts, seen, certified = [], {}, {}
    widths = {}
    def left():
        return limit - charged - (time.monotonic() - started)

    def probe(fac, fragments, label):
        body = kernel.assembled(space, fragments)
        key = kernel.digest((shape.wrap(fac) if fac else '') + '\0' + body)
        if key in seen:
            return seen[key]
        if left() < 1 or len(receipts) >= check_cap - int(fac is not None) or len(body) > 85000:
            return False
        rec = check(fac, body, min(left(), 22))
        ok = rec['accepted'] and left() >= 0
        receipts.append(dict(label=label, hash=key, accepted=ok, timeout=rec['timeout'], seconds=rec['seconds']))
        seen[key] = ok
        return ok

    def finish(parts, stage):
        if probe(None, parts, stage + '/original'):
            return dict(stage=stage, body=kernel.assembled(space, parts), charged=limit-left(),
                        checks=receipts, widths=widths, solved=sorted(certified))
        return None

    for stage in ('exact', 'model'):
        menus = {}
        for i, fac in enumerate(factors):
            answer = answers.get(i) if stage == 'model' else None
            steps = routes({**space['params'], **fac['bind']}, fac, answer)
            scope_steps = steps[:4]
            if scope_steps:
                options = [kernel.certificate(space, fac, kernel.EMPTY, extra=line) for line in scope_steps]
                if len(scope_steps) > 1:
                    options.append(kernel.certificate(space, fac, kernel.EMPTY, extra='\n'.join(scope_steps)))
                if answer:
                    for plan in answer.get('plans', [])[:2]:
                        if plan['axis'] is not None or plan['split']:
                            opts = dict(kernel.EMPTY, axis=plan['axis'], split=plan['split'])
                            options.append(kernel.certificate(space, fac, opts, extra=scope_steps[0]))
                menus[i] = list(dict.fromkeys(options))
        widths[stage] = {str(i): len(opts) for i, opts in menus.items()}
        if not menus:
            continue
        # Let the original verifier discharge factors with no selected producer.
        direct = [certified.get(i, opts[0]) for i, opts in menus.items()]
        won = finish(direct, stage)
        if won:
            return won
        for i, opts in menus.items():
            if i in certified:
                continue
            for fragment in opts:
                if not probe(factors[i], [*certified.values(), fragment], stage + '/projection'):
                    continue
                certified[i] = fragment
                won = finish(list(certified.values()), stage)
                if won:
                    return won
                break
        if certified:
            # Compose a new local producer with ordinary certificates for its untouched siblings.
            for rank in range(3):
                parts = []
                for i, fac in enumerate(factors):
                    plans = answers.get(i, {}).get('plans', []) if stage == 'model' else []
                    plan = plans[min(rank-1, len(plans)-1)] if rank and plans else kernel.EMPTY
                    parts.append(certified.get(i) or kernel.certificate(space, fac, plan, tactic=not plans and rank==1))
                won = finish(parts, stage)
                if won:
                    return won
    return dict(stage=None, charged=limit-left(), checks=receipts, widths=widths, solved=sorted(certified))


def file_stage(row, raw, bank, limit, charged, route_factory=default_routes):
    tick = time.monotonic()
    cat = sc.Catalog.from_extracted(raw, sc.ext.LIBRARY)
    target = sc.ext.target_of(cat, row)
    space = shape.build(cat, target)
    original = raw.decode()
    if not space:
        return dict(stage=None, charged=charged+time.monotonic()-tick, checks=[])
    def check(fac, body, sec):
        context = shape.source(raw, space, space['base'], fac) if fac else original
        return sc.ext.verify_one(context, shape.source(raw, space, body, fac), sec)
    result = search(cat, target, space, bank, check, limit, charged+time.monotonic()-tick,
                    32 if limit>300 else 18, route_factory)
    if result['stage']:
        result['region'] = space['region']
        result['replay'] = check(None, result['body'], 90)
        assert result['replay']['accepted']
    return result


def latency_charge(space, bank):
    # Conservative extra charge for reused first-layer cards, even if an earlier tier already paid.
    answers = old.replies(space, bank)
    return sum(v['seconds'] for v in {kernel.digest(v['question']):v for v in answers.values()}.values())


def source_search(row, raw, banks, limit, route_factory=default_routes):
    before = parent.source_search(row, raw, banks, limit)
    if before['combined'] or before['charged_seconds'] >= limit:
        return before
    tick = time.monotonic()
    cat = sc.Catalog.from_extracted(raw, sc.ext.LIBRARY)
    space = shape.build(cat, sc.ext.target_of(cat, row))
    bank = banks.get('factors', {})
    delay = latency_charge(space, bank) if space else 0
    result = file_stage(row, raw, bank, limit, before['charged_seconds']+delay+(time.monotonic()-tick), route_factory)
    before['charged_seconds'] = result['charged']
    if result['stage']:
        before.update(combined=True, stage='inverse-'+result['stage'], body=result['body'],
                      region=result['region'], replay=result['replay'])
    return before


def evaluate(group, route_factory=default_routes, out=OUT):
    rows = old.base.old.rows(group)
    folder = out/group
    folder.mkdir(exist_ok=True, parents=True)
    table = read(old.OUT/(group+'-spaces.json'))
    bank = old.complete_bank(group)
    replays = {v['task']:v for v in read(parent.OUT/(group+'-full-replays.json'))}
    def one(row):
        k = row['task']
        dest = folder/(k+'.json')
        if dest.exists():
            return
        prev = read(parent.OUT/group/(k+'.json'))
        won = replays[k]['ours'] if k in replays else prev['ours']
        limit = old.base.LIMIT[group]
        if won or not table[k] or prev['charged'] >= limit:
            r = dict(stage='prior' if won else None, charged=prev['charged'], checks=[])
        else:
            raw = sc.source(row, 'development' if group=='development' else 'holdout')
            r = file_stage(row, raw, bank, limit, prev['charged']+latency_charge(table[k], bank), route_factory)
        r.update(task=k, group=row['group'], ours=bool(r['stage']), external=prev['external'], service=prev['service'])
        dump(dest, r)
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(one, rows))
    banks = read(parent.OUT/(group+'-bank.json'))
    def cold(row):
        k = row['task']
        prev = read(folder/(k+'.json'))
        if prev['stage'] not in ('model', 'exact'):
            return None
        raw = sc.source(row,'development' if group=='development' else 'holdout')
        r = source_search(row, raw, banks, old.base.LIMIT[group], route_factory)
        return dict(task=k, ours=r['combined'], stage=r.get('stage'), charged=r['charged_seconds'],
                    match=r.get('body')==prev['body'], native=r.get('replay'))
    with ThreadPoolExecutor(max_workers=2) as pool:
        replay = [r for r in pool.map(cold,rows) if r is not None]
    dump(out/(group+'-full-replays.json'), replay)


def repository(route_factory=default_routes, out=OUT, module_check=None):
    g = 'cortenmm'
    sc.p.rep.environment()
    incoming = read(parent.OUT/'cortenmm-bodies.json')
    meta = {m['id']:m for m in sc.inventory(g)}
    bank = old.complete_bank(g)
    tasks = [k for k in read(old.OUT/(g+'-jobs.json')) if k not in incoming]
    folder = out/g
    folder.mkdir(exist_ok=True, parents=True)
    with sc.masked_project():
        cat = sc.Catalog(g)
        sources = [(k, cat.target_by_pos[meta[k]['file'],meta[k]['line'],meta[k]['name']]) for k in tasks]
        planned = [(k,t,shape.build(cat,t,masked=True)) for k,t in sources]
    def one(job):
        k,t,space = job
        dest = folder/(kernel.digest(k)[:22]+'.json')
        if dest.exists():
            return read(dest)
        m = meta[k]
        raw = (sc.p.SRC/m['file']).read_bytes()
        with sc.scratch() as tmp:
            work=Path(tmp)
            sc.copy_source(work)
            def check(fac, body, sec):
                if module_check:
                    return module_check(work, m, raw, space, fac, body, sec)
                (work/m['file']).write_bytes(shape.source(raw,space,body,fac).encode())
                tick=time.monotonic()
                try:
                    rec=sc.p.verify(work,m['file'],m['name'],timeout=sec)
                    return dict(accepted=rec['verified'],timeout=False,seconds=time.monotonic()-tick)
                except subprocess.TimeoutExpired:
                    return dict(accepted=False,timeout=True,seconds=time.monotonic()-tick)
            r=search(cat,t,space,bank,check,160,latency_charge(space,bank),12,route_factory)
        r['task']=k
        dump(dest,r)
        return r
    with ThreadPoolExecutor(max_workers=2) as pool:
        records=list(pool.map(one,planned))
    added={}
    for r in records:
        if r['stage'] and sc.trial(g,{**incoming,**added,r['task']:r['body']},meta)[0]['verified']:
            added[r['task']]=r['body']
    final,_=sc.trial(g,{**incoming,**added},meta)
    assert final['verified']
    dump(out/'cortenmm-additions.json',added)
    dump(out/'cortenmm-joint.json',dict(incoming=len(incoming),tested=len(records),added=list(added),replay=final))


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('group', choices=('development','new','cortenmm','file'))
    ap.add_argument('--source', type=Path)
    ap.add_argument('--target')
    ap.add_argument('--bank', type=Path)
    ap.add_argument('--seconds', type=int, default=300)
    a = ap.parse_args()
    if a.group == 'file':
        import json
        print(json.dumps(source_search(dict(task=a.target, benchmark='VeruSAGE-Bench', group='file'),
                         a.source.read_bytes(),read(a.bank) if a.bank else {},a.seconds),ensure_ascii=False))
    elif a.group == 'cortenmm':
        repository()
    else:
        evaluate(a.group)
