"""A separate export step supplies only exact-question responses to an outcome-blind search."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse

import constructive_trial as latest
from source_portfolio import digest,source_search,sc

old,prev=latest.old,latest.prev
RUN=sc.p.STUDY/'04-results/20261120-010'
OUT=RUN/'01-outputs'


def prepare(group,include_construction):
    bank={}
    for name,root in [('observer',old.OUT),('substitution',prev.OUT),('construction',latest.OUT)]:
        if name=='construction' and not include_construction:
            continue
        spaces=sc.read(root/(group+'-spaces.json'))
        entries={}
        files=list((root/(group+'-answers')).glob('*.json'))
        if name=='construction':
            assert all(latest.answer(group,k).exists() for ks in sc.read(root/(group+'-questions.json')) for k in ks)
        else:
            assert len(files)==len(sc.read(root/(group+'-allocation.json'))['questions'])
        answers=[sc.read(f) for f in files]
        for ans in sorted(answers,key=lambda r:r.get('task') or r['prompt_for']):
            k=ans.get('task') or ans['prompt_for']
            question=spaces[k]['question']
            entries.setdefault(digest(question),dict(response=ans.get('response'),seconds=ans['seconds']))
        bank[name]=entries
    sc.p.rep.dump(OUT/(group+('-bank.json' if include_construction else '-ghost-bank.json')),bank)


def run(group,part):
    rows=old.rows(group)
    is_ghost=part=='ghost'
    bank=sc.read(OUT/(group+('-ghost-bank.json' if is_ghost else '-bank.json')))
    folder=OUT/group
    folder.mkdir(exist_ok=True)
    def one(row):
        dest=folder/(row['task']+'.json')
        if dest.exists():
            return
        raw=sc.source(row,'development' if group=='development' else 'holdout')
        cat=sc.Catalog.from_extracted(raw,sc.ext.LIBRARY)
        t=sc.ext.target_of(cat,row)
        construction=t and (t.mode=='exec' or (t.mode=='proof' and t.result))
        if bool(construction)==is_ghost:
            return
        result=source_search(row,raw,bank,1200 if group=='development' else 300)
        sc.p.rep.dump(dest,result)
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(one,rows))
    print(group,part,len(list(folder.glob('*.json'))),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('phase',choices=('bank','run'))
    parser.add_argument('group',choices=('development','new'))
    parser.add_argument('part',choices=('ghost','construction'))
    a=parser.parse_args()
    if a.phase=='bank':
        prepare(a.group,a.part=='construction')
    else:
        run(a.group,a.part)
