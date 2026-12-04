"""Post-hoc attribution: compare frozen blind instances with actual argument syntax at intervened sites."""
from collections import defaultdict

import typed_edge_trial as trial

sc, base, search, evidence = trial.sc, trial.base, trial.search, trial.evidence
p, w = sc.p, search.w


def supplied_arguments(stmt, target, engine):
    # Substitute only preceding immutable, simple let names in enclosing blocks, outside-in.
    levels = []
    child = stmt
    while child.parent is not None and child != target.node:
        parent = child.parent
        if parent.type=='block':
            levels.append([s for s in parent.named_children if s.end_byte<=child.start_byte])
        child = parent
    env = {}
    def expression(node):
        return w.substitute(engine.normalize(w.term(node,env),target),env)
    for earlier in reversed(levels):
        for node in earlier:
            if node.type=='declaration_with_attrs':
                node=next((c for c in node.named_children if c.type=='let_declaration'),node)
            if node.type!='let_declaration':
                continue
            pat, val = p.arg(node,'pattern'), p.arg(node,'value')
            if pat and pat.type=='identifier':
                name = p.txt(pat)
                if val is not None and not any('mutable' in c.type for c in node.children):
                    env[name] = expression(val)
                else:
                    env.pop(name,None)
    call = stmt.named_children[0]
    fn = p.arg(call,'function')
    if fn.type=='generic_function':
        fn = p.arg(fn,'function')
    _, args = p.call(call)
    if fn.type=='field_expression':
        args = [p.arg(fn,'value'),*args]
    return tuple(expression(arg) for arg in args)


def main():
    meta = {r['id']:r for r in sc.inventory('cortenmm')}
    observed = base.read(evidence.OUT/'reference-interventions.json')
    wanted = {r['target']:r for r in observed['rows'] if any(c['consumer_errors'] for c in r['checks'])}
    blind = {}
    with sc.masked_project() as mask:
        engine = search.Interfaces(sc.Catalog('cortenmm',tasks=list(meta.values())))
        for k in wanted:
            row = meta[k]
            d = engine.cat.target_by_pos[row['file'],row['line'],row['name']]
            local = search.Local(engine,d)
            ranked = local.edges()
            families = defaultdict(list)
            for producer, consumer, fact in ranked:
                families[fact].append((producer,consumer))
            def key(a,b):
                return (a.rule.name,a.values,b.rule.name,b.values)
            blind[k] = dict(terms=set(local.nodes),producers={(a.rule.name,a.values) for a,_ in local.producers()},
                            ranked={key(a,b) for a,b,_ in ranked},
                            menu={key(a,b) for group in list(families.values())[:8] for a,b in group[:12]})
    compare(meta,wanted,blind,mask,trial.OUT)


def compare(meta,wanted,blind,mask,output):
    # Original proof bodies first become accessible here. They only identify the two reference call sites.
    engine = search.Interfaces(sc.Catalog('cortenmm',tasks=list(meta.values())))
    all_names = {d.name for d in engine.cat.decls if d.mode=='proof' and not d.library}
    rows = []
    for k, observed_row in wanted.items():
        row = meta[k]
        target = engine.cat.target_by_pos[row['file'],row['line'],row['name']]
        body = p.arg(target.node,'body')
        statements = [s for s in p.rep.walk(body) if s.type=='expression_statement']
        by_start = {s.start_byte:s for s in statements}
        sites = evidence.edges(target,all_names)
        for check,(lo,_,producer,_) in zip(observed_row['checks'],sites):
            assert producer==check['removed']
            for consumer in check['consumer_errors']:
                args = supplied_arguments(by_start[lo],target,engine)
                lines = {(a,b) for a,b,name in check['later'] if name==consumer}
                following = [s for s in statements if (s.start_point.row+1,s.end_point.row+1) in lines
                             and evidence.statement_call(s,all_names)==consumer]
                assert following
                for s in following:
                    vals = supplied_arguments(s,target,engine)
                    key = (producer,args,consumer,vals)
                    snap = blind[k]
                    rows.append(dict(target=k,producer=producer,consumer=consumer,consumer_line=s.start_point.row+1,
                                     producer_arguments=list(map(w.show,args)),consumer_arguments=list(map(w.show,vals)),
                                     producer_args_in_domain=[a in snap['terms'] for a in args],
                                     consumer_args_in_domain=[v in snap['terms'] for v in vals],
                                     producer_instance=(producer,args) in snap['producers'],
                                     ranked_instance=key in snap['ranked'],menu_instance=key in snap['menu']))
    base.dump(output/'argument-recall.json',dict(mask=dict(mask),rows=rows))


if __name__=='__main__':
    main()
