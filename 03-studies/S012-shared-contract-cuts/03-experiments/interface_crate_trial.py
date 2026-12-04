"""Apply the frozen interface compiler to the remaining CortenMM functions, then verify one crate."""
from concurrent.futures import ThreadPoolExecutor
from itertools import zip_longest
from pathlib import Path
import argparse
import subprocess
import time

import interface_trial_run as base
import recurrence_trial as recurrence
from witness_native import install


sc = base.sc
OUT = base.RUN.parent / '20261120-027' / '01-outputs'


def initial_bodies():
    stages = [recurrence.t.parent.OUT / 'cortenmm-bodies.json',
              *(stage.OUT / 'cortenmm-additions.json' for stage in
                (recurrence.parent.previous, recurrence.parent, recurrence, base.prior.prior))]
    bodies = {}
    for path in stages:
        for key, body in base.read(path).items():
            if key in bodies and body != bodies[key]:
                raise ValueError('Conflicting prior patches for ' + key)
            bodies[key] = body
    if len(bodies) != 64:
        raise ValueError('Missing incoming portfolio')
    return bodies


def families_for(catalog, row):
    target = catalog.target_by_pos[row['file'], row['line'], row['name']]
    if sc.p.arg(target.node, 'body').text.strip(b'{} \t\r\n'):
        raise ValueError('Target implementation visible')
    view = base.streams(catalog, target, None)
    return view[1] if view else {}


def diagnose():
    """Trace existing checked hashes to families; reproduce checks missing a verifier summary."""
    sc.p.rep.environment()
    portfolio = initial_bodies()
    inventory = sc.inventory('cortenmm')
    meta = {row['id']:row for row in inventory}
    labels = {}
    missing = []
    with sc.masked_project():
        catalog = sc.Catalog('cortenmm', tasks=inventory)
        for path in sorted((OUT/'local').glob('*.json')):
            record = base.read(path)
            key = record['task']
            families = families_for(catalog, meta[key])
            bodies = {base.digest(body):body for group in families.values() for body in group}
            if len(bodies) != record['candidates']:
                raise ValueError('Candidate count changed: ' + key)
            labels[key] = list(families)
            for check in record['checks']:
                body = bodies[check['hash']]
                if not check['summary']:
                    missing.append((key, body))
    diagnostics = []
    for key, body in missing:
        result, _ = sc.trial('cortenmm', {**portfolio, key:body}, meta)
        diagnostics.append(dict(task=key, hash=base.digest(body), exit=result['exit'],
                                verified=result['verified'], messages=[e['message'] for e in result['errors']],
                                tool_message=result.get('raw_tool_error'), summary=result['summary']))
    base.dump(OUT/'diagnosis.json', dict(families=labels, missing_summary=diagnostics))


def main():
    sc.p.rep.environment()
    portfolio = initial_bodies()
    inventory = sc.inventory('cortenmm')
    meta = {m['id']:m for m in inventory}
    pending = [k for k in meta if k not in portfolio]
    assert len(meta) == 114 and len(pending) == 50
    spaces = {}
    with sc.masked_project() as mask:
        catalog = sc.Catalog('cortenmm', tasks=inventory)
        for k in pending:
            start = time.monotonic()
            families = families_for(catalog, meta[k])
            candidates = list(dict.fromkeys(body for batch in zip_longest(*families.values())
                                             for body in batch if body))
            spaces[k] = (candidates, time.monotonic()-start)
    base.dump(OUT / 'screen.json', dict(mask=dict(mask), targets={k:len(v[0]) for k,v in spaces.items()}))
    def screen(k):
        path = OUT / 'local' / (base.digest(k)[:24] + '.json')
        if path.exists():
            return base.read(path)
        candidates, setup = spaces[k]
        passed = []
        checks = []
        tick = time.monotonic()
        if candidates:
            with sc.scratch() as temp:
                root = Path(temp)
                sc.copy_source(root)
                for body in candidates[:12]:
                    left = 160-setup-(time.monotonic()-tick)
                    if left < 1:
                        break
                    install(root, sc.p.SRC, {**portfolio, k:body}, meta)
                    left = 160-setup-(time.monotonic()-tick)
                    if left < 1:
                        break
                    try:
                        result = sc.p.verify(root, meta[k]['file'], meta[k]['name'], timeout=min(30,left))
                    except subprocess.TimeoutExpired:
                        result = dict(verified=False, summary='timeout')
                    ok = result['verified'] and setup+time.monotonic()-tick <= 160
                    checks.append(dict(hash=base.digest(body), accepted=ok, summary=result['summary']))
                    if ok:
                        passed.append(body)
        record = dict(task=k, candidates=len(candidates), checks=checks, winners=passed,
                      seconds=setup+time.monotonic()-tick)
        base.dump(path, record)
        return record
    initial, _ = sc.trial('cortenmm', portfolio, meta)
    if not initial['verified']:
        raise RuntimeError('Incoming portfolio did not verify: ' + str(initial))
    with ThreadPoolExecutor(max_workers=2) as executor:
        reports = list(executor.map(screen, pending))
    added = {}
    joint = []
    for record in reports:
        key = record['task']
        for body in record['winners']:
            result, _ = sc.trial('cortenmm', {**portfolio, **added, key:body}, meta)
            joint.append(dict(task=key, body_hash=base.digest(body), result=result))
            if result['verified']:
                added[key] = body
                break
    final, _ = sc.trial('cortenmm', {**portfolio, **added}, meta)
    if not final['verified']:
        raise RuntimeError('Final portfolio did not verify: ' + str(final))
    base.dump(OUT / 'joint.json', dict(n=len(meta), incoming=len(portfolio), scanned=len(pending),
              eligible=sum(bool(v[0]) for v in spaces.values()), checks=sum(len(r['checks']) for r in reports),
              local_winners=sum(bool(r['winners']) for r in reports), added=added, joint=joint,
              simultaneous=len(portfolio)+len(added), initial=initial, final=final))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--diagnose', action='store_true')
    if parser.parse_args().diagnose:
        diagnose()
    else:
        main()
