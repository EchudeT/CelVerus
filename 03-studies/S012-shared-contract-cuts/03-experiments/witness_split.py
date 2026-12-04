"""Register disjoint-project files by identifier before any transfer inference or score inspection."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys

from contract_cases import TASKS
import scoped_run as sc

RUN=sc.p.STUDY/'04-results/20261120-021'
OUT=RUN/'01-outputs'
SALT='S012-021-independent-project-v1'


def sha(data):
    return sha256(data).hexdigest()


def register():
    cohorts=[p for p in sorted((sc.p.STUDY/'04-results').glob('*/*.json'))
             if p.name in ('cohort.json','fresh.json','holdout.json','new.json')]
    old=set()
    for p in cohorts:
        old.update(v['group'] for v in sc.read(p) if v.get('benchmark')=='VeruSAGE-Bench')
    projects=('ST','VE')
    assert not (old&set(projects))
    rows=[]
    for g in projects:
        group=sorted(TASKS.glob(g+'__*.rs'),key=lambda p:sha((SALT+'/'+p.stem).encode()))
        for file in group[:4]:
            rows.append(dict(task=file.stem,benchmark='VeruSAGE-Bench',group=g,
                             input=file.relative_to(sc.ext.ROOT).as_posix(),sha256=sha(file.read_bytes())))
    assert len(rows)==8 and len({r['sha256'] for r in rows})==8
    sc.p.rep.dump(RUN/'project-split.json',dict(prior_manifests=[p.relative_to(sc.p.STUDY).as_posix() for p in cohorts],
                  prior_projects=sorted(old),salt=SALT,population={g:len(list(TASKS.glob(g+'__*.rs'))) for g in projects},
                  rows=rows))


if __name__=='__main__':
    if sys.argv[1]=='register':
        register()
    elif sys.argv[1]=='official':
        import observer_external
        observer_external.main(sc.read(RUN/'project-split.json')['rows'],OUT/'official')
