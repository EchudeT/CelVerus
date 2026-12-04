"""Audit transfer overlap and run fresh Verus searches after renaming development source symbols."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import json

from relational_trial import OUT,RUN,t,sc,read,dump,digest,native,method


def fingerprint(raw,row):
    cat=sc.Catalog.from_extracted(raw,sc.ext.LIBRARY)
    d=sc.ext.target_of(cat,row)
    if not d:return None
    return declaration_fingerprint(d)


def declaration_fingerprint(d):
    symbols={}
    def walk(n):
        if n.type in method.sr.COMMENTS:return ()
        if n.is_named and n.type in ('identifier','type_identifier','field_identifier'):
            symbol=n.text.decode()
            return (n.type,symbols.setdefault(symbol,len(symbols)))
        return (n.type,tuple(walk(c) for c in n.children if c.type not in method.sr.COMMENTS)) if n.child_count else (n.type,n.text.decode())
    sig=[walk(c) for c in d.node.children if c!=sc.p.arg(d.node,'body') and c.type not in method.sr.COMMENTS]
    return digest(json.dumps(sig))


def overlap():
    hist={}
    for path in sorted((sc.p.STUDY/'04-results').glob('*/*.json')):
        if path.name not in ('cohort.json','cohorts.json','fresh.json','holdout.json','new.json'):continue
        obj=read(path)
        for rows in ([obj] if isinstance(obj,list) else obj.values()):
            for v in rows:
                if v.get('benchmark')=='VeruSAGE-Bench':hist.setdefault(v['task'],v)
    annotations={}
    for v in hist.values():
        fp=fingerprint(sc.ext.source(v),v)
        if fp:annotations.setdefault(fp,[]).append(v['task'])
    records=[]
    for v in read(RUN/'project-split.json')['rows']:
        fp=fingerprint(sc.ext.source(v),v)
        records.append(dict(task=v['task'],exact_raw_hash_overlap=any(old['sha256']==v['sha256'] for old in hist.values()),
                            target_signature=fp,signature_matches=annotations.get(fp,[]) if fp else None))
    dump(OUT/'overlap.json',dict(prior_tasks=len(hist),prior_projects=sorted({v['group'] for v in hist.values()}),
         prior_resolved_signatures=sum(map(len,annotations.values())),transfer=records))


def renamed(row):
    raw=sc.source(row,'development')
    cat=sc.Catalog.from_extracted(raw,sc.ext.LIBRARY);d=sc.ext.target_of(cat,row)
    libs={v.name for v in cat.decls if v.library}
    fields={n.text.decode() for n in sc.p.rep.walk(d.node) if n.type=='field_identifier'}
    names={v.name for v in cat.decls if not v.library and v.name not in libs and '_' in v.name}
    names.update(v for v in d.params if v not in fields|libs|{'self'} and len(v)>1)
    names.add(d.name)
    prefix='local_rename_'
    while prefix.encode() in raw:prefix+='_'
    mapping={v:prefix+str(i) for i,v in enumerate(sorted(names))}
    pattern=re.compile(r'\b(?:'+'|'.join(map(re.escape,mapping))+r')\b')
    def rename(text):return pattern.sub(lambda m:mapping[m.group()],text)
    new=rename(raw.decode()).encode()
    renamed_row=dict(row,task=row['task'][:len(row['task'])-len(d.name)]+mapping[d.name])
    cat2=sc.Catalog.from_extracted(new,sc.ext.LIBRARY)
    d2=sc.ext.target_of(cat2,renamed_row)
    assert d2 and d2.name==mapping[d.name]
    report=dict(task=row['task'],symbols=len(mapping),new_hash=digest(new.decode()))
    # Both searches construct all candidates again without any model answer or previous proof bodies.
    for label,data,item in (('original',raw,row),('renamed',new,renamed_row)):
        v=native(item,data,180,0,None)
        report[label]=dict(accepted=bool(v['stage']),checks=len(v['checks']),seconds=v['charged'],native=v.get('replay'))
    return report


def perturb():
    replays=read(OUT/'development-full-replays.json')
    new={v['task'] for v in replays if v['ours']}
    rows=[v for v in t.old.base.old.rows('development') if v['task'] in new]
    with ThreadPoolExecutor(max_workers=2) as pool:
        cases=list(pool.map(renamed,rows))
    dump(OUT/'renamed-sources.json',cases)


if __name__=='__main__':
    import sys
    if sys.argv[1]=='overlap':overlap()
    elif sys.argv[1]=='rename':perturb()
