"""Preselect new system inputs with two visible proof interfaces, independently of search results."""
from hashlib import sha256
import argparse

import interface_transfer as old
from witness_generalization import fingerprint
from witness_split import TASKS

sc = old.sc
RUN = old.RUN.parent / '20261120-032'
OUT = RUN / '01-outputs'
SALT = 's012/producer-consumer-system-transfer/v1'


def prior_ids():
    known = set()
    def collect(obj):
        if isinstance(obj,list):
            for value in obj:
                collect(value)
        elif isinstance(obj,dict):
            if obj.get('benchmark')=='VeruSAGE-Bench' and 'task' in obj:
                known.add(obj['task'])
            else:
                for value in obj.values():
                    collect(value)
    for path in RUN.parent.glob('*/*.json'):
        if path.parent!=RUN and path.name in ('cohort.json','cohorts.json','fresh.json','holdout.json',
                                               'new.json','split.json','project-split.json','panel.json'):
            collect(old.read(path))
    known.update(d.name.rsplit('__',1)[0] for d in sc.ext.ROOT.glob('03-studies/*/04-results/*/outputs/*')
                 if d.is_dir())
    return known


def row(path,raw):
    return dict(task=path.stem,benchmark='VeruSAGE-Bench',group=path.stem.split('__',1)[0],
                input=path.relative_to(sc.ext.ROOT).as_posix(),sha256=sha256(raw).hexdigest())


def register():
    known=prior_ids()
    groups=('ST','VE','NR','OS')
    files=[p for g in groups for p in TASKS.glob(g+'__*.rs')]
    shapes=set()
    for path in files:
        if path.stem in known:
            raw=path.read_bytes()
            shapes.add(fingerprint(raw,row(path,raw)))
    selected=[];counts={}
    for group in groups:
        paths=[p for p in files if p.stem.startswith(group+'__') and p.stem not in known]
        count=0
        for path in sorted(paths,key=lambda p:sha256((SALT+p.stem).encode()).digest()):
            raw=path.read_bytes(); meta=row(path,raw)
            cat=sc.Catalog.from_extracted(raw,sc.ext.LIBRARY)
            d=sc.ext.target_of(cat,meta)
            if not d or d.mode!='proof':
                continue
            declarations=[v for v in cat.decls if not v.library and v is not d and v.mode=='proof'
                          and sc.p.clause(v.node,'ensures')]
            if len(declarations)<2:
                continue
            token_shape=fingerprint(raw,meta)
            if not token_shape or token_shape in shapes:
                continue
            shapes.add(token_shape)
            selected.append(dict(meta,visible_proofs=len(declarations),signature=token_shape))
            count+=1
            if count==4:
                break
        counts[group]=dict(unseen=len(paths),selected=count)
    old.dump(RUN/'panel.json',dict(salt=SALT,counts=counts,rows=selected))
    print(counts,flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('action',choices=('register','official'))
    if parser.parse_args().action=='register':
        register()
    else:
        old.observer_external.main(old.read(RUN/'panel.json')['rows'],OUT/'official')
