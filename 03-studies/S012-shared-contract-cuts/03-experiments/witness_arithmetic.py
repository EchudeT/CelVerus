"""One domain equality under the goal operator, then an instantiated vstd identity."""
from itertools import product
import re
import witness_index as w
import path_induction as p


def normal(t):
    if t[0] in ('as:int','as:nat'):
        return normal(t[1])
    return (t[0],*(normal(v) for v in t[1:]))


def replace_one(t,old,new):
    if t==old:
        return new
    return (t[0],*(replace_one(v,old,new) for v in t[1:]))


def numeric(t):
    return t[0] in ('%','/','+','-','*')


def simplify(t,known):
    if t in known:
        return known[t]
    op=t[0]
    a=tuple(simplify(x,known) for x in t[1:])
    v=(op,*a)
    if v in known:
        return known[v]
    if op=='*' and ('0',) in a:
        return ('0',)
    if op=='+' and ('0',) in a:
        return a[a.index(('0',))-1]
    return v


def arith_plan(cat,t,vis,term_nodes,all_derivations=False):
    pre=[normal(w.term(n,alias=cat.alias)) for n in p.clause(t.node,'requires')]
    goals=[normal(w.term(n,alias=cat.alias)) for n in p.clause(t.node,'ensures')]
    if len(goals)!=1 or goals[0][0]!='==' or not numeric(goals[0][1]) or goals[0][2]!=('0',):
        return None
    initial=goals[0][1]
    zero={e[1]:e[2] for e in pre if e[0]=='==' and e[2]==('0',)}
    targets=set(x for e in [*pre,*goals] for x in w.walkterm(e) if x[0].startswith('fn:'))
    material={normal(key):value for key,value in term_nodes.items() if key==normal(key)}
    def render(e):
        if e in material:
            return material[e]
        if e[0].startswith('fn:'):
            name=e[0][3:]
            defs=[d for d in cat.byname.get(name,()) if not d.library]
            gps=t.generics
            gen=next((d.generics for d in defs if d.generics.keys()==gps.keys()),{})
            return name+('::<'+', '.join(gen)+'>' if gen else '')+'('+', '.join(render(x) for x in e[1:])+')'
        if e[0].startswith('as:'):
            return '('+render(e[1])+' as '+e[0][3:]+')'
        if numeric(e):
            return '('+render(e[1])+' '+e[0]+' '+render(e[2])+')'
        return w.show(e)
    def domain_call(d,env):
        name=vis[d]
        if d.generics:
            if not set(d.generics)<=set(t.generics):
                return None
            name+='::<'+', '.join(d.generics)+'>'
        return name+'('+', '.join(render(env[k]) for k in d.params)+');'
    rewrites=[]
    positive={}
    for d in vis:
        if d.library or d.kind or len(d.params)>3:
            continue
        for n in p.clause(d.node,'ensures'):
            e=normal(w.term(n,d.params,cat.alias))
            if e[0] not in ('==','>') or len(e)!=3 or not e[1][0].startswith('fn:'):
                continue
            lhs,rhs=e[1:]
            if not (numeric(rhs) or (e[0]=='>' and rhs==('0',))):
                continue
            for target in targets:
                env={}
                if not w.unify(lhs,target,env) or set(env)!=set(d.params):
                    continue
                call=domain_call(d,env)
                if call is None:
                    continue
                if e[0]=='>':
                    positive.setdefault(target,call)
                else:
                    rewrites.append((target,w.substitute(rhs,env),call))
    # Index known zero facts, including one justified interface expansion per fact.
    facts={v:(z,()) for v,z in zero.items()}
    for old,new,cmd in rewrites:
        for key,v in zero.items():
            if old in set(w.walkterm(key)):
                facts.setdefault(replace_one(key,old,new),(v,(cmd,)))
    def reductions(t,used):
        if t in facts:
            used.add(t)
            return facts[t][0]
        return simplify((t[0],*(reductions(a,used) for a in t[1:])),{})
    derivations=[]
    for old,new,domain in rewrites:
        if old not in set(w.walkterm(initial)):
            continue
        alternatives=[new]
        if new[0] in ('*','+') and new[1]!=new[2]:
            alternatives.append((new[0],new[2],new[1]))
        for repl in alternatives:
            expanded=replace_one(initial,old,repl)
            for d in vis:
                if not d.library or not d.params or any(ty!='int' for ty in d.params.values()):
                    continue
                for n in p.clause(d.node,'ensures'):
                    e=normal(w.term(n,d.params))
                    if e[0]!='==' or e[1][0]!=expanded[0]:
                        continue
                    env={}
                    if not w.unify(e[1],expanded,env) or set(env)!=set(d.params):
                        continue
                    used=set()
                    if reductions(w.substitute(e[2],env),used)!=goals[0][2]:
                        continue
                    def z(x):
                        if numeric(x):
                            return '('+z(x[1])+' '+x[0]+' '+z(x[2])+')'
                        if x[0].isdigit():
                            return x[0]
                        return '('+render(x)+' as int)'
                    commands=[*(positive[v] for v in sorted(set(env.values())|{old}) if v in positive),
                              domain,*(cmd for v in sorted(used) for cmd in facts[v][1])]
                    commands.append('assert('+z(old)+' == '+z(new)+');')
                    if repl!=new:
                        commands.append('assert('+z(old)+' == '+z(repl)+') by (nonlinear_arith) requires '+z(old)+' == '+z(new)+';')
                    commands.extend('assert('+z(v)+' == 0);' for v in sorted(used))
                    # Keep integer operands explicit at the standard-library boundary.
                    commands.append(vis[d]+'('+', '.join(z(env[k]) for k in d.params)+');')
                    uniq=list(dict.fromkeys(commands))
                    derivations.append((len(uniq),d.key,dict((k,render(v)) for k,v in env.items()),uniq))
    if not derivations:
        return None
    choices=[dict(kind='arithmetic_normalization',rule=name,bindings=env,body='{\n'+'\n'.join(cmd)+'\n}')
             for _,name,env,cmd in sorted(derivations,key=lambda rec:(rec[0],rec[1],rec[3]))]
    return choices if all_derivations else choices[0]
