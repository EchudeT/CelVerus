"""Remove one earlier proof call and locate any precondition error on a later project call."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess

import interface_crate_trial as crate

sc = crate.sc
base = crate.base
RUN = base.RUN.parent / '20261120-031'
OUT = RUN / '01-outputs'


def statement_call(node, names):
    if node.type != 'expression_statement' or not node.named_children:
        return None
    call = node.named_children[0]
    if call.type != 'call_expression':
        return None
    function = sc.p.arg(call, 'function')
    if function.type == 'generic_function':
        function = sc.p.arg(function,'function')
    name = sc.p.txt(function).split('::')[-1].split('.')[-1]
    return name if name in names else None


def edges(decl, names):
    sites = []
    for block in sc.p.rep.walk(sc.p.arg(decl.node,'body')):
        if block.type != 'block':
            continue
        calls = [(n,statement_call(n,names)) for n in block.named_children]
        calls = [(n,name) for n,name in calls if name]
        for i,(node,name) in enumerate(calls):
            later = [(n.start_point.row+1,n.end_point.row+1,other) for n,other in calls[i+1:] if name!=other]
            if later:
                sites.append((node.start_byte,node.end_byte,name,later))
    return sorted(sites)


def main():
    sc.p.rep.environment()
    incoming = crate.initial_bodies()
    rows = sc.inventory('cortenmm')
    pending = [m for m in rows if m['id'] not in incoming]
    catalog = sc.Catalog('cortenmm',tasks=rows)
    names = {d.name for d in catalog.decls if not d.library and d.mode=='proof'}
    initial,_ = sc.trial('cortenmm',{}, {m['id']:m for m in rows})
    if not initial['verified']:
        raise ValueError('Original reference crate did not verify')
    def inspect(row):
        decl=catalog.target_by_pos[row['file'],row['line'],row['name']]
        sites=edges(decl,names)
        checks=[]
        if sites:
            with sc.scratch() as folder:
                root=Path(folder)
                sc.copy_source(root)
                path=root/row['file']
                source=path.read_bytes()
                for lo,hi,name,later in sites[:2]:
                    erased=re.sub(rb'[^\r\n]',b' ',source[lo:hi])
                    path.write_bytes(source[:lo]+erased+source[hi:])
                    try:
                        native=sc.p.verify(root,row['file'],row['name'],timeout=35)
                    except subprocess.TimeoutExpired:
                        native=dict(verified=False,summary='timeout',errors=[])
                    observed=set()
                    for error in native['errors']:
                        if 'precondition' not in error['message'].lower():
                            continue
                        for file,line,*_ in error['spans']:
                            if file.replace('\\','/')==row['file']:
                                observed.update(n for a,b,n in later if a<=line<=b)
                    checks.append(dict(removed=name,later=later,consumer_errors=sorted(observed),
                                       verified=native['verified'],summary=native['summary'],
                                       messages=[e['message'] for e in native['errors']]))
        return dict(target=row['id'],sites=len(sites),checks=checks)
    with ThreadPoolExecutor(max_workers=2) as workers:
        records=list(workers.map(inspect,pending))
    base.dump(OUT/'reference-interventions.json',dict(original=initial,n=len(records),
              eligible=sum(bool(r['sites']) for r in records),
              checks=sum(len(r['checks']) for r in records),
              dependent=sum(any(c['consumer_errors'] for c in r['checks']) for r in records),rows=records))


if __name__=='__main__':
    main()
