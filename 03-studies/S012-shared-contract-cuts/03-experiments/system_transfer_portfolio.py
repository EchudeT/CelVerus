"""Fresh native run of the same deterministic portfolio on both registered transfer cohorts."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import time

import cut_site_trial as cut
import interface_trial as interface
import scoped_run as sc
from quantified_interfaces import compile_space

RUN = sc.p.STUDY / '04-results/20261120-006'
OUT = RUN / '01-outputs'
BUDGET = 300


def candidates(row, raw, target, cat):
    body = sc.p.arg(target.node, 'body').text.decode()
    for block in interface.plans(compile_space(cat, target), None):
        statements = block[1:-1] if target.mode == 'proof' else 'proof ' + block
        yield 'interface', '{\n' + statements + '\n' + body[1:]
    for block in sc.packages(sc.build(cat, target), None):
        patch = block if not body.strip('{} \t\r\n') else block[:-1] + '\n' + body[1:]
        yield 'scope', patch
    previous = sc.ext.make_space(row, raw)
    for item in previous['core']:
        yield 'legacy/' + item['kind'], item['body']
    for family in previous['families']:
        for patch in family['options'][family['default']]:
            yield 'legacy/' + family['kind'], patch


def solve(job):
    group, row = job
    destination = OUT / group / (row['task'] + '.json')
    if destination.exists():
        return sc.read(destination)
    start = time.monotonic()
    raw = sc.source(row, 'holdout')
    original = raw.decode()
    cat = sc.Catalog.from_extracted(raw, sc.ext.LIBRARY)
    target = sc.ext.target_of(cat, row)
    record = dict(task=row['task'], group=row['group'], accepted=False, stage=None, checks=[])
    seen = set()
    if target:
        body = sc.p.arg(target.node, 'body')
        lo, hi = body.start_byte, body.end_byte
        record['region'] = [lo, hi]
        for stage, patch in candidates(row, raw, target, cat):
            left = BUDGET - (time.monotonic() - start)
            if left < 1:
                break
            fingerprint = sha256(patch.encode()).hexdigest()
            if fingerprint in seen:
                continue
            seen.add(fingerprint)
            changed = (raw[:lo] + patch.encode() + raw[hi:]).decode()
            result = sc.ext.verify_one(original, changed, min(35, left))
            record['checks'].append(dict(stage=stage, sha256=fingerprint, **result))
            if result['accepted'] and time.monotonic() - start <= BUDGET:
                record.update(accepted=True, stage=stage, body=patch)
                break
    record['seconds'] = time.monotonic() - start
    if record['accepted']:
        record['replay'] = sc.ext.verify_one(original, changed, 90)
        assert record['replay']['accepted']
    sc.p.rep.dump(destination, record)
    return record


if __name__ == '__main__':
    cohorts = {'fresh32': sc.read(interface.RUN / 'fresh.json'),
               'new16': sc.read(cut.RUN / 'cohorts.json')['new']}
    for group in cohorts:
        (OUT / group).mkdir(exist_ok=True, parents=True)
    jobs = [(g, row) for g, rows in cohorts.items() for row in rows]
    assert len({row['task'] for _, row in jobs}) == len(jobs)
    with ThreadPoolExecutor(max_workers=3) as pool:
        records = list(pool.map(solve, jobs))
    print(len(records), sum(r['accepted'] for r in records), flush=True)
