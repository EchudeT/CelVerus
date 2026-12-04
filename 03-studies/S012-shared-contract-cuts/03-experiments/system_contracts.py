"""Ground guarded project lemmas in the scope of a systems proof function."""
from collections import defaultdict
from functools import lru_cache
from itertools import islice, product
import re

import path_induction as p
import witness_index as w
from witness_search import local_nodes, method_call

RUN = p.STUDY/'04-results/20261119-012'
OUT = RUN/'01-outputs'
MAX_TERMS, MAX_CALLS = 48, 24
COMMENTS = re.compile(r'//[^\n]*|/\*.*?\*/|#\[trigger\]', re.S)
NUMERIC = {'u8','u16','u32','u64','usize','int','nat','i32','i64','{integer}'}


def clean(text):
    return ' '.join(COMMENTS.sub(' ',text).split())


def clauses(d, kind):
    return [n for n in p.clause(d.node,kind) if n.type not in ('line_comment','block_comment')]


def atoms(fact):
    yield fact
    if fact[0]=='&&':
        yield from atoms(fact[1])
        yield from atoms(fact[2])
    elif fact[0] in ('<','<=','>','>=') and fact[1][0] in ('<','<=','>','>='):
        yield from atoms(fact[1])
        yield (fact[0],fact[1][2],fact[2])


class Grounder:
    def __init__(self, cat):
        self.cat = cat
        self.decls = {d.key:d for d in cat.decls if not d.library}
        aliases = defaultdict(set)
        for raw in cat.modules.values():
            for name,ty in re.findall(rb'\btype\s+(\w+)\s*=\s*([\w:]+)\s*;',raw):
                aliases[name.decode()].add(ty.decode())
        self.aliases = {k:next(iter(v)) for k,v in aliases.items() if len(v)==1}
        self.rules = [d for d in cat.rules if len(d.params)<=4 and not d.result
                      and (not d.library or all(t in NUMERIC for t in d.params.values()))]
        self.forms = {}
        for d in self.rules:
            self.forms[d] = tuple(self.term(n,d) for n in clauses(d,'ensures')+clauses(d,'requires'))

    @lru_cache(None)
    def lookup(self, source, name):
        base = name.split('::')[-1]
        choices = [d for d in self.cat.byname.get(base,[]) if not d.library and d.mode=='spec']
        if name.startswith('Self::'):
            choices = [d for d in choices if d.owner==source.owner and d.module==source.module]
        elif '::' in name:
            suffix = name.removeprefix('crate::')
            choices = [d for d in choices if d.key==suffix or d.key.endswith('::'+suffix)]
        else:
            choices = [d for d in choices if not d.kind]
            local = [d for d in choices if d.module==source.module]
            choices = local or choices
        return choices[0] if len(choices)==1 else None

    def normalize(self,t,d):
        op = t[0]
        if op.startswith('fn:'):
            decl = self.lookup(d,op[3:])
            if decl:
                op = 'fn:crate::'+decl.key
        return (op,*(self.normalize(x,d) for x in t[1:]))

    def term(self,n,d):
        return self.normalize(w.term(n,d.params),d)

    def ty(self,t,scope):
        op = t[0]
        if len(t)==1 and op in scope.params:
            return scope.params[op]
        if re.fullmatch(r'[0-9]+',op):
            return '{integer}'
        if op.startswith('as:'):
            return op[3:]
        if op.startswith('fn:crate::'):
            decl = self.decls.get(op[10:])
            return decl.result if decl else ''
        if op in ('.len',):
            return 'nat'
        if len(t)>1 and op in ('.last','.first','[]','.drop_last','.drop_first','.push'):
            owner = self.ty(t[1],scope)
            m = re.fullmatch(r'Seq<(.+)>',owner)
            if m:
                return m[1] if op in ('.last','.first','[]') else owner
        if op in ('%','/','+','*','-') and len(t)==3:
            return self.ty(t[1],scope)
        if op in ('==','!=','>','<','>=','<=','==>','&&','||','<==>'):
            return 'bool'
        return ''

    def render(self,t,scope,nodes):
        if t in nodes:
            return nodes[t]
        op = t[0]
        if op.startswith('opaque:') or op.startswith('$') or op in ('?','fn:old','fn:final'):
            raise ValueError('non-ground expression')
        if not t[1:] and not op.startswith('fn:'):
            if op not in scope.params and not re.fullmatch(r'[0-9]+|true|false|[\w:]+::[A-Z_]+',op):
                raise ValueError('unknown free variable')
            return op
        args = [self.render(x,scope,nodes) for x in t[1:]]
        if op.startswith('fn:crate::'):
            decl = self.decls.get(op[10:])
            if decl is None:
                raise ValueError('unresolved function')
            name = self.cat.call_owner(decl,scope)
            if not name:
                raise ValueError('inaccessible function')
            if decl.generics and set(decl.generics)<=set(scope.generics):
                name += '::<'+', '.join(decl.generics)+'>'
            return name+'('+', '.join(args)+')'
        return w.show((op,*[(a,) for a in args]))

    def seeds(self,scope):
        nodes = {(arg,):arg for arg in scope.params}
        facts = []
        for n in clauses(scope,'ensures')+clauses(scope,'requires'):
            facts.append(self.normalize(w.term(n),scope))
            for v in local_nodes(n):
                if v.type in ('identifier','integer_literal','call_expression','binary_expression',
                              'type_cast_expression','field_expression','index_expression','self','unary_expression'):
                    nodes.setdefault(self.normalize(w.term(v),scope),clean(p.txt(v)))
        anchors = set(nodes)
        extra = set()
        for t in list(nodes):
            if not t[0].startswith('fn:crate::'):
                continue
            decl = self.decls.get(t[0][10:])
            if decl is None or len(decl.params)!=len(t)-1:
                continue
            body = p.arg(decl.node,'body')
            if body is None or b'open spec fn' not in decl.node.text[:body.start_byte-decl.node.start_byte]:
                continue
            env = dict(zip(decl.params,t[1:]))
            for child in body.named_children:
                for v in local_nodes(child):
                    if v.type in ('call_expression','binary_expression','type_cast_expression','index_expression'):
                        term = w.substitute(self.term(v,decl),env)
                        extra.add(term)
        for t in sorted(extra,key=lambda e:(w.weight(e),e)):
            if len(nodes)>=MAX_TERMS:
                break
            try:
                nodes.setdefault(t,self.render(t,scope,nodes))
            except ValueError:
                continue
        ordered = sorted(nodes,key=lambda e:(e not in [(k,) for k in scope.params],e not in anchors,w.weight(e),e))
        return {t:nodes[t] for t in ordered[:MAX_TERMS]},anchors,facts

    def guard(self,d,scope,actual):
        guards=[]
        for n in clauses(d,'requires'):
            # Substitute tokens in the declaration's lexical context, once. Inserted actuals already
            # belong to the caller. Avoid capture in guards that introduce their own binders.
            if any(v.type in w.QUANT for v in p.rep.walk(n)):
                raise ValueError('guard contains binder')
            def replace(match):
                name=match[0]
                if name in actual:
                    return '('+actual[name]+')'
                if name=='Self' and d.owner!=scope.owner:
                    if not re.fullmatch(r'\w+',d.owner):
                        raise ValueError('unresolved receiver')
                    return 'crate::'+'::'.join((*d.module,d.owner))
                if d.module!=scope.module and match.string[match.end():].lstrip().startswith(('(','::<')):
                    dec=self.lookup(d,name)
                    if dec:
                        return self.cat.call_owner(dec,scope) or name
                return name
            raw=clean(p.txt(n))
            guards.append(re.sub(r'(?<![\w.:])\b[A-Za-z_]\w*',replace,raw))
        return guards

    def matches(self,scope,d,nodes,anchors,facts,*,per_rule=4):
        path=self.cat.call_owner(d,scope)
        if not path or ('self' in d.params and not (d.owner==scope.owner and d.module==scope.module and 'self' in scope.params)):
            return []
        root_constructors={part[0] for e in anchors for part in w.walkterm(e)
                           if part[0].startswith(('fn:','.','field:'))}
        patterns={s for f in self.forms[d] for s in w.walkterm(f) if len(s)>1 or s[0].startswith('fn:')}
        constructors={s[0] for s in patterns if s[0].startswith(('fn:','.','field:'))}
        shared=constructors & root_constructors
        matches=[]
        for pattern in sorted(patterns,key=lambda t:(-w.weight(t),t)):
            if not (pattern[0] in shared or pattern[0].startswith('fn:') or pattern[0] in ('%','/','<<','>>','&','*','[]')):
                continue
            for e in nodes:
                if e[0]!=pattern[0]:
                    continue
                env={}
                if w.unify(pattern,e,env) and all(k in d.params and v in nodes for k,v in env.items()):
                    matches.append((env, min(12,w.weight(pattern))+(4 if e in anchors else 0)))
        if not matches and not shared:
            return []
        if d.library and not matches:
            return []
        approx={t:self.ty(t,scope) for t in nodes}
        def compatible(v,role):
            a,b=approx[v],d.params[role]
            if role=='self':
                return v==('self',)
            if a==b:
                return True
            a,b=self.aliases.get(a,a),self.aliases.get(b,b)
            return a==b or a=='{integer}' and b in NUMERIC
        seed_envs={}
        for env,weight in matches+[({},0)]:
            if any(approx[v] and not compatible(v,k) for k,v in env.items()):
                continue
            key=tuple(sorted(env.items()))
            seed_envs[key]=max(weight,seed_envs.get(key,-1))
        # Natural join of matching fragments, respecting identity of shared formals.
        singles=sorted(seed_envs.items(),key=lambda kv:(-kv[1],kv[0]))[:24]
        for a,wa in singles:
            for b,wb in singles:
                merged=dict(a)
                if a and b and all(merged.get(k,v)==v for k,v in b) and len(set(a)|set(b))>max(len(a),len(b)):
                    merged.update(b)
                    key=tuple(sorted(merged.items()))
                    seed_envs[key]=max(seed_envs.get(key,0),max(wa,wb)+2)
        ranked={}
        factset={a for f in facts for a in atoms(f)}
        for pattern,quality in sorted(seed_envs.items(),key=lambda kv:(-kv[1],kv[0]))[:32]:
            bound=dict(pattern)
            roles=[k for k in d.params if k not in bound]
            pools=[sorted((v for v in nodes if compatible(v,k)),key=lambda v:(
                v!=(k,),v not in anchors,v not in [(a,) for a in scope.params],w.weight(v),v))[:8] for k in roles]
            for vs in islice(product(*pools),64):
                env={**bound,**dict(zip(roles,vs))}
                hits=[w.substitute(f,env) for f in self.forms[d]]
                reused=sum(f in factset for f in hits)
                overlap=sum(1 for f in hits for s in set(w.walkterm(f)) if s in anchors and len(s)>1)
                same=sum(v==(k,) for k,v in env.items())
                repeats=len(env)-len(set(env.values()))
                score=(quality + 14*reused + min(14,overlap) + 2*min(len(shared),3)
                       + 2*same - len(roles) - 3*d.library - 4*repeats)
                key=tuple(env[k] for k in d.params)
                ranked[key]=max(score,ranked.get(key,-999))
        result=[]
        for vals,score in sorted(ranked.items(),key=lambda kv:(-kv[1],kv[0]))[:per_rule]:
            env=dict(zip(d.params,vals))
            actual={k:nodes[v] for k,v in env.items()}
            if 'self' in actual:
                cmd='self.'+d.name+'('+', '.join(v for k,v in actual.items() if k!='self')+');'
            else:
                cmd=method_call(d,scope,path,env,nodes)
            if not cmd:
                continue
            try:
                guards=self.guard(d,scope,actual)
            except ValueError:
                continue
            line=('if '+' && '.join('('+g+')' for g in guards)+' { '+cmd+' }') if guards else cmd
            result.append(dict(rule=d.key,file=d.file,formal_types=d.params,actual=actual,guards=guards,
                               line=line,score=score,earlier=d.file!=scope.file or d.line<scope.line))
        return result

    def target(self,m):
        scope=self.cat.target_by_pos[m['file'],m['line'],m['name']]
        nodes,anchors,facts=self.seeds(scope)
        rows=[r for d in self.rules for r in self.matches(scope,d,nodes,anchors,facts)]
        rows.sort(key=lambda r:(-r['score'],not r['earlier'],len(r['line']),r['line']))
        seen=set()
        picks=[]
        for row in rows:
            if row['line'] not in seen:
                seen.add(row['line'])
                picks.append(row)
            if len(picks)==MAX_CALLS:
                break
        return dict(id=m['id'],pool=len(nodes),candidates=picks)


def main():
    engine=Grounder(w.Catalog('cortenmm'))
    rows=[engine.target(m) for m in engine.cat.tasks]
    p.rep.dump(OUT/'plans.json',rows)
    print('targets',len(rows),'with candidates',sum(bool(r['candidates']) for r in rows),
          'calls',sum(len(r['candidates']) for r in rows),flush=True)


if __name__=='__main__':
    main()
