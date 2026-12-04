"""Screen alternative proof bodies together, then certify selected alternatives at their original names."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import time

import source_portfolio_trial as experiment
import substitution_trial as sub

old,sc=sub.old,sub.sc
OUT=experiment.OUT
read,dump=sc.read,sc.p.rep.dump


def spread(bodies,cap):
    bodies=list(dict.fromkeys(bodies))
    if len(bodies)<=cap:
        return bodies
    return [bodies[round(i*(len(bodies)-1)/(cap-1))] for i in range(cap)]


def menus():
    base=read(old.OUT/'cortenmm-spaces.json')
    joined=read(sub.OUT/'cortenmm-spaces.json')
    iface=read(old.prior.OUT/'cortenmm-spaces.json')
    choices=read(old.prior.OUT/'cortenmm-answers.json')
    incoming={**read(old.prior.REV_BASE),**read(old.prior.OUT/'cortenmm-additions.json'),
              **read(old.OUT/'cortenmm-additions.json'),**read(sub.OUT/'cortenmm-additions.json')}
    result={}
    for key in base.keys()-incoming.keys():
        groups=[('interface',old.prior.plans(iface[key],choices.get(key)))]
        if base[key]:
            m=old.answer('cortenmm',key)
            groups.append(('observer-model',old.h.compile_plans(base[key],m['plans'] or sub.recovered('cortenmm',key,base[key]))))
            groups.append(('observer-static',old.h.compile_plans(base[key],old.h.deterministic(base[key]))))
        if joined[key]:
            p=sub.receipt('cortenmm',key)
            if p.exists():
                groups.append(('aligned-model',sub.u.packages(joined[key],read(p)['plans'])))
            groups.append(('aligned-static',sub.u.packages(joined[key],sub.u.static_plans(joined[key]))))
        plans={}
        for label,bodies in groups:
            for b in spread(bodies,6):
                if len(b)<=80000:
                    plans.setdefault(b,label)
        result[key]=[(tag,b) for b,tag in plans.items()]
    return incoming,result


def clone(header,target,body,i):
    name='s012_probe_'+str(i)
    head=re.sub(r'\bfn\s+'+re.escape(target)+r'\b','fn '+name,header,count=1)
    if head==header:
        raise ValueError('Missing target declaration '+target)
    for j,helper in enumerate(dict.fromkeys(re.findall(r'\bproof\s+fn\s+(\w+)',body))):
        body=re.sub(r'\b'+re.escape(helper)+r'\b','s012_aux_'+str(i)+'_'+str(j),body)
    body=re.sub(r'\b'+re.escape(target)+r'(?=\s*(?:::<[^;{}]+?>)?\s*\()',name,body)
    return head+'\n'+body


def screen(job):
    key,row,header,plans=job
    dest=OUT/'cortenmm-screen'/(sha256(key.encode()).hexdigest()[:24]+'.json')
    if dest.exists():
        return read(dest)
    reports=[]
    winners=[]
    undecided=[]
    file=row['file']
    source=(sc.p.SRC/file).read_bytes()
    at=row['body_end']
    pieces=[clone(header,row['name'],body,i).encode() for i,(_,body) in enumerate(plans)]
    prefix=source[:at]+b'\n'
    start=time.monotonic()
    with sc.scratch() as temp:
        work=Path(temp)
        sc.copy_source(work)
        def check(ids):
            if not ids:
                return
            left=300-(time.monotonic()-start)
            if left<=1:
                undecided.extend(ids)
                return
            line=prefix.count(b'\n')+1
            spans={}
            inserted=[]
            for i in ids:
                chunk=pieces[i]+b'\n'
                n=chunk.count(b'\n')
                spans[i]=range(line,line+n)
                line+=n
                inserted.append(chunk)
            (work/file).write_bytes(prefix+b''.join(inserted)+source[at:])
            try:
                res=sc.p.verify(work,file,'s012_probe_*',timeout=min(75,left))
            except subprocess.TimeoutExpired:
                res=dict(verified=False,summary='timeout',errors=[])
            implicated=set()
            for e in res['errors']:
                for f,n,*_ in e['spans']:
                    if f.replace('\\','/')==file:
                        implicated.update(i for i,span in spans.items() if n in span)
            summary=re.search(r'(\d+) verified,\s*(\d+) errors',res['summary'])
            reports.append(dict(size=len(ids),ids=ids,summary=res['summary'][-120:],
                                attributed=sorted(implicated),errors=[e['message'][:160] for e in res['errors'][:2]]))
            if summary and int(summary[1])==len(ids)-len(implicated):
                winners.extend(i for i in ids if i not in implicated)
            elif implicated:
                check([i for i in ids if i not in implicated])
            elif len(ids)>1:
                mid=len(ids)//2
                check(ids[:mid])
                check(ids[mid:])
            elif summary and int(summary[1])==0:
                return
            else:
                undecided.extend(ids)
        check(list(range(len(plans))))
    rec=dict(task=key,attempts=reports,count=len(plans),unknown=undecided,
             successful=[dict(stage=plans[i][0],body=plans[i][1]) for i in winners])
    dump(dest,rec)
    return rec


def main():
    sc.p.rep.environment()
    incoming,table=menus()
    meta={m['id']:m for m in sc.inventory('cortenmm')}
    # Only unmodified headers (plus candidate menus already frozen on the masked repository) enter the probes.
    items={(i.file,i.name,i.node.start_point.row+1):i for i in sc.p.inventory()[1]}
    jobs=[(key,meta[key],sc.p.header(items[meta[key]['file'],meta[key]['name'],meta[key]['line']]),plans)
          for key,plans in sorted(table.items())]
    (OUT/'cortenmm-screen').mkdir(exist_ok=True)
    with ThreadPoolExecutor(max_workers=2) as pool:
        rs=list(pool.map(screen,jobs))
    local={r['task']:r['successful'] for r in rs if r['successful']}
    candidates={k:bs[0]['body'] for k,bs in local.items()}
    native,_=sc.trial('cortenmm',{**incoming,**candidates},meta)
    if not native['verified']:
        candidates={}
        for k,options in sorted(local.items()):
            for opt in options:
                b=opt['body']
                if sc.trial('cortenmm',{**incoming,**candidates,k:b},meta)[0]['verified']:
                    candidates[k]=b
                    break
    final,_=sc.trial('cortenmm',{**incoming,**candidates},meta)
    assert final['verified']
    dump(OUT/'cortenmm-additions.json',candidates)
    dump(OUT/'cortenmm-joint.json',dict(incoming=len(incoming),jobs=len(jobs),menus=sum(bool(j[3]) for j in jobs),
              candidates=sum(r['count'] for r in rs),batch_calls=sum(len(r['attempts']) for r in rs),
              unknown=sum(len(r['unknown']) for r in rs),screened_positive=list(local),added=list(candidates),
              nonempty=sum(re.sub(r'\s+','',b)!='{}' for b in {**incoming,**candidates}.values()),replay=final))
    print('joint',len(incoming)+len(candidates),final['summary'],flush=True)


if __name__=='__main__':
    main()
