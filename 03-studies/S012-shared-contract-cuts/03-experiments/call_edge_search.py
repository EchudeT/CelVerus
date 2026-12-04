"""Join two repository lemma instances on an instantiated postcondition and precondition."""
from collections import defaultdict
from dataclasses import dataclass
from itertools import islice, product

import obligation_factors as factors
import system_contracts as ground
import witness_index as w

p = ground.p


def interest(t):
    return t[0].startswith(('fn:', '.', 'field:')) or t[0]=='[]'


def facts(terms):
    return tuple(dict.fromkeys(a for t in terms for a in ground.atoms(t) if not a[0].startswith('opaque:')))


def concrete_match(pattern, value):
    env={}
    if w.unify(pattern,value,env) and all(not any(n[0].startswith(('opaque:', '$')) for n in w.walkterm(v))
                                          for v in env.values()):
        return env
    return None


@dataclass(frozen=True)
class Call:
    rule: object
    values: tuple
    raw: str
    guard: str
    pre: tuple
    post: tuple
    result: str

    def guarded(self, inside=''):
        code=self.raw
        if inside:
            code+='\n'+inside
        return 'if '+self.guard+' {\n'+code+'\n}' if self.guard else '{\n'+code+'\n}'


class Interfaces(ground.Grounder):
    def __init__(self,catalog):
        super().__init__(catalog)
        self.rules=[d for d in catalog.rules if not d.library and len(d.params)<=5 and ground.clauses(d,'ensures')]
        self.pre={}
        self.post={}
        self.result_slots={}
        self.consumers=defaultdict(list)
        for d in self.rules:
            ret=p.arg(d.node,'return_type')
            slot=w.flat(ret.named_children[0]) if ret and ret.type=='named_return_type' else None
            self.result_slots[d]=slot
            variables=set(d.params) | ({slot} if slot else set())
            self.pre[d]=facts(self.term(n,d) for n in ground.clauses(d,'requires'))
            self.post[d]=facts(self.normalize(w.term(n,variables),d) for n in ground.clauses(d,'ensures'))
            for a in self.pre[d]:
                self.consumers[a[0]].append((d,a))

    def open_terms(self,roots,target):
        """Read one-expression visible definitions for at most two rounds, preserving actual arguments."""
        reached=set(roots)
        wave=set(roots)
        for _ in range(2):
            new=set()
            for t in sorted(wave,key=lambda v:(w.weight(v),v)):
                if not t[0].startswith('fn:crate::'):
                    continue
                d=self.decls.get(t[0][10:])
                body=p.arg(d.node,'body') if d is not None and d.mode=='spec' else None
                if body is None or len(t)-1!=len(d.params) or len(body.text)>850:
                    continue
                if d.module!=target.module and b'open' not in d.node.text[:body.start_byte-d.node.start_byte]:
                    continue
                children=[v for v in body.named_children if 'comment' not in v.type]
                if len(children)==1:
                    rhs=w.substitute(self.term(children[0],d),dict(zip(d.params,t[1:])))
                    new.update(v for v in w.walkterm(rhs) if w.weight(v)<=28 and not v[0].startswith('opaque:'))
            wave=set(sorted(new-reached,key=lambda v:(w.weight(v),v))[:72])
            reached.update(wave)
        return reached


class Local:
    def __init__(self,engine,target):
        self.engine=engine
        self.target=target
        self.nodes,anchors,_=engine.seeds(target)
        self.slot='edge_witness'
        header=target.node.text.split(b'{',1)[0].decode(errors='replace')
        while self.slot in header or self.slot in target.params:
            self.slot+='_'
        def surface(kind):
            return facts(engine.normalize(w.term(n),target) for n in ground.clauses(target,kind))
        self.known=set(surface('requires'))
        self.goals=set(surface('ensures'))
        self.goal_terms=engine.open_terms({s for t in self.goals for s in w.walkterm(t)},target)
        terms=engine.open_terms(anchors,target)
        for t in sorted(terms,key=lambda v:(w.weight(v),v)):
            if len(self.nodes)>=100:
                break
            try:
                self.nodes.setdefault(t,engine.render(t,target,self.nodes))
            except ValueError:
                continue
        self.by_head=defaultdict(list)
        for t in self.nodes:
            self.by_head[t[0]].append(t)
        self.visible={d:engine.cat.call_owner(d,target) for d in engine.rules if d is not target}
        self.visible={d:path for d,path in self.visible.items() if path}
        self.types={v:engine.ty(v,target) for v in self.nodes}
        self.cache={}

    def compatible(self,t,ty,return_type=None):
        actual=return_type if t==(self.slot,) else self.types.get(t) or self.engine.ty(t,self.target)
        if not actual:
            return True
        alias=self.engine.aliases
        a,b=alias.get(actual,actual),alias.get(ty,ty)
        return a==b or a=='{integer}' and b in ground.NUMERIC or actual in self.target.generics or ty=='Self' and t==('self',)

    def bindings(self,d,env,return_type=None):
        if any(k not in d.params or not self.compatible(v,d.params[k],return_type) for k,v in env.items()):
            return
        rest=[k for k in d.params if k not in env]
        if len(rest)>2:
            return
        pools=[]
        for k in rest:
            choices=[t for t in self.nodes if self.types[t] and self.compatible(t,d.params[k])
                     and (k!='self' or t==('self',))]
            choices.sort(key=lambda t:(t not in [(n,) for n in self.target.params],w.weight(t),t))
            pools.append(choices[:4])
        for values in islice(product(*pools),12):
            full={**env,**dict(zip(rest,values))}
            yield tuple(full[k] for k in d.params)

    def call(self,d,values):
        key=(d,values)
        if key in self.cache:
            return self.cache[key]
        self.cache[key]=None
        env=dict(zip(d.params,values))
        nodes={**self.nodes,(self.slot,):self.slot}
        try:
            actual={k:self.engine.render(t,self.target,nodes) for k,t in env.items()}
            guards=self.engine.guard(d,self.target,actual)
        except ValueError:
            return None
        path=self.visible[d]
        if 'self' in env:
            path='('+actual['self']+').'+d.name
        args=[v for k,v in actual.items() if k!='self']
        if d.generics and set(d.generics)<=set(self.target.generics):
            path+='::<'+', '.join(d.generics)+'>'
        raw=path+'('+', '.join(args)+');'
        slot=self.engine.result_slots[d]
        if slot and self.slot not in raw:
            raw='let '+self.slot+' = '+raw
            env[slot]=(self.slot,)
        pre=tuple(w.substitute(t,env) for t in self.engine.pre[d])
        post=tuple(w.substitute(t,env) for t in self.engine.post[d])
        call=Call(d,values,raw,' && '.join('('+g+')' for g in guards),pre,post,d.result)
        self.cache[key]=call
        return call

    def relevance(self,terms):
        terms=set(terms)
        shared={s for t in terms for s in w.walkterm(t) if interest(s) and s in self.goal_terms}
        return 16*len(terms & self.goals)+sum(min(6,w.weight(t)) for t in shared)

    def producers(self):
        ranked=[]
        for d in self.visible:
            patterns=(*self.engine.pre[d],*self.engine.post[d])
            seeds={():0} if not d.params else {}
            for atom in patterns:
                for pat in w.walkterm(atom):
                    if not interest(pat) and pat!=atom:
                        continue
                    for term in self.by_head.get(pat[0],()):
                        env=concrete_match(pat,term)
                        if env is None or not env or not env.keys()<=d.params.keys():
                            continue
                        key=tuple(sorted(env.items()))
                        score=min(w.weight(pat),12)+6*(term in self.known)
                        seeds[key]=max(seeds.get(key,0),score)
            if not seeds:
                continue
            best={}
            for seed,score in sorted(seeds.items(),key=lambda v:-v[1])[:16]:
                for values in self.bindings(d,dict(seed)):
                    c=self.call(d,values)
                    if not c:
                        continue
                    rating=score+self.relevance(c.post)+6*len(set(c.pre)&self.known)
                    best[c]=max(best.get(c,0),rating)
            ranked.extend(sorted(best.items(),key=lambda v:-v[1])[:8])
        return sorted(ranked,key=lambda v:-v[1])[:140]

    def edges(self):
        found={}
        for producer,source_score in self.producers():
            for provided in producer.post:
                if provided in self.known or w.weight(provided)>45:
                    continue
                for d,pat in self.engine.consumers.get(provided[0],()):
                    if d not in self.visible or d is producer.rule:
                        continue
                    env=concrete_match(pat,provided)
                    if env is None or not env and d.params:
                        continue
                    for vals in self.bindings(d,env,producer.result):
                        consumer=self.call(d,vals)
                        if not consumer:
                            continue
                        match=self.relevance(consumer.post)
                        if not match:
                            continue
                        # A high-scoring consumer both addresses the exit and has supported other premises.
                        support=len(set(consumer.pre)&(self.known|set(producer.post)))
                        before=(d.file!=self.target.file or d.line<self.target.line)
                        rating=3*match+4*support+min(24,source_score)+2*before
                        key=(producer,consumer,provided)
                        found[key]=rating
        return sorted(found,key=lambda k:(-found[k],len(k[0].raw)+len(k[1].raw),k[0].raw,k[1].raw))[:160]


def prepare(engine,target):
    if not target or target.mode!='proof' or p.arg(target.node,'body') is None:
        return None
    local=Local(engine,target)
    edges=local.edges()
    if not edges:
        return None
    space=factors.build(engine.cat,target)
    if not space:
        return None
    groups=defaultdict(list)
    for a,b,fact in edges:
        if len(groups[fact])<12:
            groups[fact].append((a,b))
    groups=dict(islice(groups.items(),8))
    labels=[]
    for t in groups:
        try:
            label=engine.render(t,target,{**local.nodes,(local.slot,):local.slot})
        except ValueError:
            label=w.show(t)
        labels.append(label)
    goal=' && '.join(ground.clean(p.txt(n)) for n in ground.clauses(target,'ensures'))
    question=local_question(goal,labels)
    return dict(space=space,target=target,groups=list(groups.values()),labels=labels,question=question)


def local_question(goal,labels):
    question=None
    if len(labels)>1 and len(goal)<=460:
        lines=['Select up to two facts to carry into the next lemma call. Return {"pick":[0]}.','Goal '+goal]
        for i,label in enumerate(labels):
            if len(label)>260 or len('\n'.join(lines))+len(label)>1180:
                break
            lines.append(f'{i} {label}')
        if len(lines)>=4:
            question='\n'.join(lines)
    return question


def programs(graph,selected=()):
    groups=graph['groups']
    ordered=list(dict.fromkeys([*selected,*range(len(groups))]))
    # Lift a model-selected cut into the concrete producer-consumer bindings that realize it.
    plans=[]
    if selected:
        plans.append([edge for i in selected for edge in groups[i]])
    target=graph['target']
    pooled=[e for group in groups for e in group]
    earlier=[e for e in pooled if all(c.rule.file!=target.file or c.rule.line<target.line for c in e)]
    plans.extend([earlier,pooled])
    plans.extend(groups[i] for i in ordered)
    plans.extend([edge] for i in ordered for edge in groups[i][:2])
    seen=set()
    for edges in plans:
        if not edges:
            continue
        def emit(side):
            snippets=[]
            for a,b in edges:
                if side=='producer':
                    code=a.guarded()
                elif side=='consumer':
                    code=b.guarded()
                else:
                    code=a.guarded(b.guarded())
                snippets.append(code)
            return factors.restore(graph['space'],'\n'.join(dict.fromkeys(snippets)))
        body=emit('both')
        if body not in seen and len(body)<=110000:
            seen.add(body)
            yield dict(body=body,producer=emit('producer'),consumer=emit('consumer'),
                       edges=len(edges),calls=list(dict.fromkeys(c.raw for e in edges for c in e)))
