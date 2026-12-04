"""Ground producer-to-consumer joins on positive projections of visible specification predicates."""
from collections import defaultdict, deque
from functools import lru_cache
from itertools import islice
import time

import call_edge_arguments as attribution
import typed_edge_trial as typed

search, sc, base = typed.search, typed.sc, typed.base
p, w = search.p, search.w
OUT = typed.RUN.parent/'20261121-002'/'01-outputs'
ORDER = {'<','<=','>','>='}


def conjuncts(t):
    if t[0]=='&&' and len(t)==3:
        yield from conjuncts(t[1])
        yield from conjuncts(t[2])
    elif t[0] in ORDER and t[1][0] in ORDER:
        yield from conjuncts(t[1])
        yield (t[0],t[1][2],t[2])
    elif not t[0].startswith('opaque:'):
        yield t


def positive(node,engine,d,variables):
    node=p.unwrap(node)
    if node.type=='big_and_expression':
        for child in node.named_children:
            if 'comment' not in child.type:
                yield from positive(child,engine,d,variables)
    else:
        yield from conjuncts(engine.normalize(w.term(node,variables),d))


class Interfaces(search.Interfaces):
    def __init__(self,cat):
        super().__init__(cat)
        self.consumers=defaultdict(list)
        for d in self.rules:
            def clauses(kind,variables):
                return tuple(dict.fromkeys(t for n in search.ground.clauses(d,kind)
                                          for t in positive(n,self,d,variables)))
            self.pre[d]=clauses('requires',d.params)
            self.post[d]=clauses('ensures',set(d.params)|{self.result_slots[d]})
            for premise in self.pre[d]:
                self.consumers[premise[0]].append((d,premise))

    @lru_cache(maxsize=8192)
    def project(self,root,scope):
        facts={root:0}
        wave=deque([root])
        while wave and len(facts)<32:
            fact=wave.popleft()
            if facts[fact]>=2 or not fact[0].startswith('fn:crate::'):
                continue
            d=self.decls.get(fact[0][10:])
            if not d or d.mode!='spec' or d.result!='bool' or len(d.params)!=len(fact)-1:
                continue
            body=p.arg(d.node,'body')
            if body is None or len(body.text)>1400:
                continue
            if d.module!=scope.module and b'open' not in d.node.text[:body.start_byte-d.node.start_byte]:
                continue
            children=[c for c in body.named_children if 'comment' not in c.type]
            if len(children)!=1:
                continue
            env=dict(zip(d.params,fact[1:]))
            for term in positive(children[0],self,d,d.params):
                value=w.substitute(term,env)
                if value not in facts and w.weight(value)<=48 and len(facts)<32:
                    facts[value]=facts[fact]+1
                    wave.append(value)
        return tuple(facts)


def interleave(tables,limit):
    queues=deque(deque(group) for group in tables if group)
    while queues and limit:
        queue=queues.popleft()
        yield queue.popleft()
        limit-=1
        if queue:
            queues.append(queue)


class Local(search.Local):
    def __init__(self,engine,target):
        super().__init__(engine,target)
        self.known={v for n in search.ground.clauses(target,'requires') for t in positive(n,engine,target,())
                    for v in engine.project(t,target)}
        self.goal_heads={s[0] for s in self.goal_terms if search.interest(s)}
        for t in sorted(self.known,key=lambda t:(w.weight(t),t)):
            if len(self.nodes)>=100:
                break
            if t not in self.nodes:
                try:
                    self.nodes[t]=engine.render(t,target,self.nodes)
                except ValueError:
                    continue
                self.by_head[t[0]].append(t)
                self.types[t]=engine.ty(t,target)

    def priority(self,call):
        support=sum(t in self.known for t in call.pre)
        roots=sum(v in [(k,) for k in self.target.params] for v in call.values)
        size=sum(w.weight(v) for v in call.values)
        return 6*support+3*roots-min(size,30)

    def sources(self):
        groups=defaultdict(dict)
        for call,score in self.producers():
            groups[call.rule][call]=score+self.priority(call)
        for d in self.visible:
            # The caller's formal arguments supply cheap typed seeds even when their facts are implicit.
            if len(d.params)>2:
                continue
            for values in self.bindings(d,{}):
                if any(t not in [(k,) for k in self.target.params] for t in values):
                    continue
                call=self.call(d,values)
                if call:
                    groups[d][call]=max(groups[d].get(call,-1000),self.priority(call)+min(9,self.relevance(call.post)))
        queues=[sorted(group.items(),key=lambda x:(-x[1],x[0].raw)) for group in groups.values()]
        queues.sort(key=lambda g:(-g[0][1],g[0][0].raw))
        return list(interleave(queues,140))

    def joins(self,sources):
        pairs=defaultdict(dict)
        for a,source_score in sources:
            available={t for post in a.post for t in self.engine.project(post,self.target)}
            for middle in sorted(available-self.known,key=lambda t:(w.weight(t),t)):
                for rule,pat in self.engine.consumers.get(middle[0],()):
                    if rule not in self.visible or rule is a.rule:
                        continue
                    env=search.concrete_match(pat,middle)
                    if env is None or not env and rule.params:
                        continue
                    for values in self.bindings(rule,env,a.result):
                        b=self.call(rule,values)
                        if b is None:
                            continue
                        heads={s[0] for t in b.post for s in w.walkterm(t) if search.interest(s)}
                        overlap=len(heads & self.goal_heads)
                        relevance=self.relevance(b.post)
                        if not (overlap or relevance):
                            continue
                        missing=sum(t not in available and t not in self.known for t in b.pre)
                        derived=middle not in a.post
                        score=(int(not missing),min(30,relevance)+4*min(4,overlap)-4*missing,
                               min(20,source_score),int(derived),-sum(w.weight(v) for v in (*a.values,*b.values)))
                        pairs[a.rule,b.rule][a,b,middle]=score
        def order(item):
            (a,b,t),score=item
            return (*(-n for n in score),a.raw,b.raw,t)
        queues=[sorted(g.items(),key=order) for g in pairs.values()]
        queues.sort(key=lambda q:order(q[0]))
        return [edge for edge,_ in interleave(queues,160)]


def group_edges(ranked):
    families=defaultdict(list)
    for a,b,t in ranked:
        if len(families[t])<12:
            families[t].append((a,b))
    return dict(islice(families.items(),8))


def extracted(cat,d):
    if not d or d.mode!='proof' or p.arg(d.node,'body') is None:
        return None
    local=Local(Interfaces(cat),d)
    families=group_edges(local.joins(local.sources()))
    space=search.factors.build(cat,d) if families else None
    if not space:
        return None
    labels=[]
    for fact in families:
        try:
            label=local.engine.render(fact,d,{**local.nodes,(local.slot,):local.slot})
        except ValueError:
            label=w.show(fact)
        labels.append(label)
    goal=' && '.join(search.ground.clean(p.txt(n)) for n in search.ground.clauses(d,'ensures'))
    return dict(space=space,target=d,groups=list(families.values()),labels=labels,
                question=search.local_question(goal,labels))


def scan(meta,portfolio):
    observed=base.read(typed.evidence.OUT/'reference-interventions.json')
    diagnosis={r['target']:r for r in observed['rows'] if any(c['consumer_errors'] for c in r['checks'])}
    pending=[k for k in meta if k not in portfolio]
    by_file=defaultdict(list)
    for k in sorted(set(pending)-diagnosis.keys(),key=lambda k:base.digest('projected-edge-v1/'+k)):
        by_file[meta[k]['file']].append(k)
    other=list(interleave(by_file.values(),8))
    selected=set(other)|diagnosis.keys()
    spaces, snapshots, screen={},{},{}
    with sc.masked_project() as mask:
        engine=Interfaces(sc.Catalog('cortenmm',tasks=list(meta.values())))
        for k in pending:
            start=time.monotonic()
            row=meta[k]
            d=engine.cat.target_by_pos[row['file'],row['line'],row['name']]
            assert not p.arg(d.node,'body').text.strip(b'{} \n\r\t')
            local=Local(engine,d)
            sources=local.sources()
            ranked=local.joins(sources)
            groups=list(group_edges(ranked).values())
            screen[k]=dict(producers=len(sources),ranked=len(ranked),families=len(groups))
            if k in selected:
                space=search.factors.build(engine.cat,d) if groups else None
                graph=dict(space=space,target=d,groups=groups,question=None) if space else None
                spaces[k]=(graph,time.monotonic()-start)
            if k in diagnosis:
                snapshots[k]=dict(terms=set(local.nodes),producers={(a.rule.name,a.values) for a,_ in sources},
                    ranked={(a.rule.name,a.values,b.rule.name,b.values) for a,b,_ in ranked},
                    menu={(a.rule.name,a.values,b.rule.name,b.values) for g in groups for a,b in g})
    base.dump(OUT/'screen.json',dict(mask=dict(mask),development=list(diagnosis),additional=other,targets=screen))
    attribution.compare(meta,diagnosis,snapshots,mask,OUT)
    return spaces,[],dict(mask)


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action',choices=('native','transfer'),default='native',nargs='?')
    if parser.parse_args().action=='transfer':
        typed.trial.transfer(extracted,OUT,typed.trial.OUT)
    else:
        typed.main(scan,OUT)
