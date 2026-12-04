"""Recompile the existing deterministic path families and combine them with the systems rollout."""
import argparse

import affine_cuts as affine
import path_induction as p
from system_contracts import OUT
from system_native import OLD, load
from system_native import proof
from witness_native import inventory, trial


def discharge(meta,edits,accepted,certificates):
    # A direct call obliges Verus to prove every requires clause at precisely this line.
    simplified={}
    for k in accepted:
        steps=certificates[k]
        if not any(c['guards'] for c in steps):
            continue
        lines=[]
        for c in steps:
            line=c['line']
            if c['guards']:
                prefix='if '+' && '.join('('+g+')' for g in c['guards'])+' { '
                if not line.startswith(prefix) or not line.endswith(' }'):
                    raise ValueError('Unexpected guarded call')
                line=line[len(prefix):-2]
            lines.append(line)
        simplified[k]='{\n'+'\n'.join(lines)+'\n}'
    initial=list(simplified)
    attempts=[]
    while simplified:
        result,diagnostics=trial('cortenmm',{**edits,**simplified},meta)
        attempts.append(dict(direct=list(simplified),native=result))
        if result['verified']:
            break
        affected=set(diagnostics)&simplified.keys()
        if not affected:
            # Keep the already certified guarded portfolio on an unattributable failure.
            simplified={}
            break
        simplified={k:v for k,v in simplified.items() if k not in affected}
    return dict(eligible=initial,direct=simplified,trials=attempts)


def path_proofs():
    frozen,items=p.inventory()
    result={}
    for item in p.targets(frozen,items,save_audit=False):
        client=p.client(item,items)
        owner,goal=client['path'].split('::')
        domains,predicates,horns=p.library(items,owner,goal)
        for edge in client['edges']:
            rules=p.schemas(horns,predicates,domains,goal,edge.split('::')[-1])
            if rules:
                result[item.file,item.name]=p.compile_client(client,rules[0],domains,edge)
                break
    _,clients=affine.load_cohort(save_audit=False)
    for item,client,laws in clients:
        options=(affine.compile_cut(client,vector,rate,binding) for vector in affine.vectors(laws)
                 for rate,binding in affine.bindings(vector,laws))
        choice=next(options,None)
        if choice:
            result[item.file,item.name]=choice
    return result


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--baseline',action='store_true')
    parser.add_argument('--cycles',action='store_true',help='try verified substitute proofs in cyclic components')
    args=parser.parse_args()
    p.rep.environment()
    meta={r['id']:r for r in inventory('cortenmm')}
    old=load(OLD/'cortenmm-replay.json')
    base={k:old['picked'][k]['body'] for k in old['joint']}
    paths=path_proofs()
    inserted={k:'\n'.join(paths[m['file'],m['name']]) for k,m in meta.items() if (m['file'],m['name']) in paths}
    if len(inserted)!=len(paths):
        raise ValueError('path patch must have an unambiguous active target')
    batch={} if args.baseline else load(OUT/'joint.json')
    added=batch.get('added',{})
    baseline={**base,**inserted}
    edits={**baseline,**added}
    native,_=trial('cortenmm',edits,meta)
    first=native
    if not native['verified'] and added:
        kept={}
        for k in sorted(added,key=lambda key:(len(batch['independent'][key]),key)):
            result,_=trial('cortenmm',{**baseline,**kept,k:added[k]},meta)
            if result['verified']:
                kept[k]=added[k]
        added=kept
        edits={**baseline,**added}
        native,_=trial('cortenmm',edits,meta)
    record=dict(count=len(edits),prior_count=len(base),paths=inserted,overlap=sorted(inserted.keys()&added.keys()),
                selected=list(edits),accepted_guarded=list(added),first=first,native=native)
    p.rep.dump(OUT/('portfolio-before.json' if args.baseline else 'portfolio-after.json'),record)
    print('portfolio',len(edits),native['summary'],flush=True)
    if not native['verified']:
        raise ValueError('portfolio did not pass together')
    if not args.baseline:
        certificates=dict(batch['independent'])
        substituted={}
        cycle_trials=[]
        retries=[]
        if args.cycles:
            cycles=load(OUT/'cycles.json')
            replacements=cycles['replacements']
            for component in cycles['graph']['cycles']:
                missing={k:proof(certificates[k]) for k in component if k in certificates and k not in edits}
                if not missing:
                    continue
                available=sorted(set(component)&replacements.keys(), key=lambda k:(k not in missing,k))
                # Try the new endpoint first to preserve accepted proofs. For a larger
                # component, also check the simultaneous replacement of all available endpoints.
                groups=[(k,) for k in available]
                if len(available)>1:
                    groups.append(tuple(available))
                for group in groups:
                    proposals={k:proof(replacements[k]) for k in group}
                    candidate={**edits,**missing,**proposals}
                    result,_=trial('cortenmm',candidate,meta)
                    cycle_trials.append(dict(component=component,replaced=list(group),native=result))
                    if result['verified']:
                        substituted.update(proposals)
                        added.update(missing)
                        certificates.update({k:replacements[k] for k in group})
                        edits,native=candidate,result
                        break
            for k in sorted(certificates.keys()-edits.keys()):
                body=proof(certificates[k])
                result,_=trial('cortenmm',{**edits,k:body},meta)
                retries.append(dict(target=k,native=result))
                if result['verified']:
                    edits[k]=added[k]=body
                    native=result
        steps={**added,**substituted}
        simplified=discharge(meta,edits,steps,certificates)
        final_edits={**edits,**simplified['direct']}
        record=dict(count=len(final_edits),selected=list(final_edits),
                    added={k:final_edits[k] for k in final_edits.keys()-baseline.keys()},
                    changed_baseline={k:final_edits[k] for k in substituted if k in baseline},
                    substitutions=list(substituted),cycle_trials=cycle_trials,remaining_trials=retries,
                    native=simplified['trials'][-1]['native'] if simplified['direct'] else native,
                    preconditions=simplified)
        p.rep.dump(OUT/'portfolio-final.json',record)
        print('final',record['count'],'unconditional',len(simplified['direct']),'of',len(simplified['eligible']),flush=True)


if __name__=='__main__':
    main()
