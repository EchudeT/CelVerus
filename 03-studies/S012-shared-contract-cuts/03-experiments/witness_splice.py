"""Open both existentials in one cut and use a proposed witness binding to re-query contracts."""
from dataclasses import dataclass
import re

import relation_splice as join

p, fs, sr = join.p, join.fs, join.sr
clauses = join.clauses


@dataclass(frozen=True)
class Open:
    name: str
    ty: str
    body: str
    call: str


def unpack(node, env, fresh, call=''):
    n = p.unwrap(node)
    if n.type != 'quantifier_expression' or not n.text.lstrip().startswith(b'exists'):
        return None
    params = next((c for c in n.named_children if c.type == 'closure_parameters'), None)
    names = sr.parameters(params) if params else {}
    if len(names) != 1:
        return None
    old, ty = next(iter(names.items()))
    values = {**env, old:fresh}
    try:
        raw = fs.replace(p.arg(n,'body'), values)
    except ValueError:
        return None
    # Trigger annotations belong to the original binder, not the new ground instance.
    raw = re.sub(r'#\s*\[\s*trigger\s*\]\s*','',raw)
    return Open(fresh,ty,raw,call) if len(raw)<=480 and fs.node(raw) is not None else None


def exposed(cat,t,prop,fresh):
    actual = fs.node(prop)
    if actual is None:
        return
    direct = unpack(actual,{},fresh)
    if direct:
        yield direct
    # A lemma with one premise provides an interface between the abstract predicate and its witness.
    # On the destination side this reads only the observable schema. Verus proves the original goal.
    for d in cat.rules:
        if d.library or d is t or d.result:
            continue
        pre = clauses(d,'requires')
        if len(pre)!=1 or not (path:=cat.call_owner(d,t)):
            continue
        env = {}
        if not join.ct.w.unify(join.form(pre[0],d.params),join.form(actual),env) or set(env)!=set(d.params):
            continue
        terms = {join.form(n):fs.text(n) for n in join.subterms(actual)}
        if any(v not in terms for v in env.values()):
            continue
        vals = {k:terms[v] for k,v in env.items()}
        call = join.ct.induction.branch.call_text(d.name if 'self' in d.params else path,d.params,vals)
        for n in clauses(d,'ensures'):
            if found:=unpack(n,vals,fresh,call):
                yield found
    reduced = fs.Focus(cat,t).reduce(prop)
    if reduced is not None and (found:=unpack(reduced,{},fresh)):
        yield found


def fresh(used,name):
    while name in used:
        name += '_'
    used.add(name)
    return name


def replace_without_capture(node, env):
    try:
        return fs.replace(node, env)
    except ValueError:
        pass
    # Rename colliding lexical binders before substituting free caller terms.
    free = sr.words(' '.join(env.values()))
    used = sr.words(fs.text(node)) | free | set(env)
    edits = []
    def visit(n, scope):
        if n.type in sr.BINDERS:
            params = next((c for c in n.named_children if c.type=='closure_parameters'), None)
            if params is None:
                raise ValueError('unknown binder')
            local = dict(scope)
            for param in params.named_children:
                key = p.arg(param,'pattern') if param.type=='parameter' else param
                if key is None or key.type!='identifier':
                    raise ValueError('unknown binding pattern')
                name = fs.text(key)
                local.pop(name,None)
                if name in free:
                    local[name] = fresh(used,'binder')
                    edits.append((key.start_byte,key.end_byte,local[name]))
            for child in n.named_children:
                if child!=params:
                    visit(child,local)
            return
        if n.type=='identifier' and fs.text(n) in scope:
            edits.append((n.start_byte,n.end_byte,scope[fs.text(n)]))
        for child in n.named_children:
            visit(child,scope)
    visit(node,{})
    raw = node.text
    for lo,hi,value in sorted(edits,reverse=True):
        raw = raw[:lo-node.start_byte]+value.encode()+raw[hi-node.start_byte:]
    renamed = fs.node(raw.decode())
    if renamed is None:
        raise ValueError('could not parse alpha-renamed expression')
    return fs.replace(renamed,env)


def disequalities(a,b):
    # Return both orientations of each congruence obligation. Preserve original Verus syntax.
    nodes_a = {join.form(n):fs.text(n) for n in join.subterms(a)}
    nodes_b = {join.form(n):fs.text(n) for n in join.subterms(b)}
    for x,y in join.ct.holes(join.form(a),join.form(b)):
        if x in nodes_a and y in nodes_b:
            yield nodes_a[x],nodes_b[y]


def build(cat,t):
    if not t or t.mode!='proof' or t.result:
        return None
    cat = cat if isinstance(cat,join.visible_transport.Catalog) else join.visible_transport.Catalog(cat)
    pre = [fs.text(n) for c in clauses(t,'requires') for n in join.ct.induction.conjuncts(c)]
    posts = [fs.text(n) for c in clauses(t,'ensures') for n in join.ct.induction.conjuncts(c)]
    used = sr.words(' '.join(pre+posts)) | set(t.params)
    u,v = fresh(used,'witness_in'), fresh(used,'witness_out')
    source = [(h,o) for h in pre if len(h)<=550 for o in exposed(cat,t,h,u)]
    if not source:
        return None
    choices = []
    for g in posts:
        if len(g)>550:
            continue
        for target in exposed(cat,t,g,v):
            for given, donor in source:
                if donor.ty and target.ty and donor.ty!=target.ty:
                    continue
                gaps = list(disequalities(fs.node(donor.body),fs.node(target.body)))
                if not gaps or not any(u in sr.words(x) and v in sr.words(y) for x,y in gaps):
                    continue
                left,right = next((x,y) for x,y in gaps if u in sr.words(x) and v in sr.words(y))
                env = {k:ty for k,ty in t.params.items() if k in sr.words(left+' '+right)}
                ty = donor.ty or target.ty
                card = '\n'.join(['Fill '+v+' so the two observations agree. Return JSON {"terms":["expression"]}, up to two alternatives.',
                                  'Known object: '+left,'Needed object: '+right,
                                  'Locals: '+', '.join(k+': '+s for k,s in {**env,u:ty}.items()),
                                  'Required type: '+(ty or 'inferred')])
                if len(card)<=840:
                    choices.append((len(card),dict(source=donor,dest=target,env=env,ty=ty,pre=pre,
                            given=given,goal=g,left=left,right=right,prompt=card,target=t,cat=cat)))
    if not choices:
        return None
    state = min(choices,key=lambda x:x[0])[1]
    state['index'] = join.Index(cat,t,render=replace_without_capture)
    return state


def terms(s,reply):
    if not isinstance(reply,dict) or not isinstance(reply.get('terms'),list):
        return []
    names = sr.words(s['left']+' '+s['right']) | set(s['env']) | {s['source'].name,'as','nat','int'}
    names.discard(s['dest'].name)
    return join.unique(x for raw in reply['terms'][:2] if (x:=join.safe.expr(raw))
                       and len(x)<=120 and sr.words(x)<=names)


def defaults(s):
    u = s['source'].name
    vals = [u]
    if s['ty'] in ('nat','int','usize','u64','u32'):
        vals.extend(u+' + '+v for v,ty in s['env'].items() if ty==s['ty'])
    return vals[:2]


def programs(s,values,frozen=False):
    u,v = s['source'],s['dest']
    known = fs.node(u.body)
    context = [u.body,s['given'],*s['pre']]
    env = {**s['target'].params,u.name:s['ty']}
    groups = []
    for term in values:
        grounded = fs.replace(fs.node(v.body),{v.name:term})
        query = fs.replace(fs.node(v.body),{v.name:u.name}) if frozen else grounded
        actions = []
        for left,right in disequalities(known,fs.node(query)):
            for a,b in ((left,right),(right,left)):
                eq = '('+a+') == ('+b+')'
                for act in s['index'].match(eq,context,env):
                    if join.normalized(act.fact)==join.normalized(eq) and act.call not in [r.call for r in actions]:
                        actions.append(act)
        intro = ([u.call] if u.call else []) + ['let '+u.name+' = choose |'+u.name+
                       (': '+s['ty'] if s['ty'] else '')+'| '+u.body+';']
        group = []
        for explicit in (False,True):
            steps = list(intro)
            for a in actions[:1]:
                if explicit:
                    steps.extend('assert(('+x+'));' for x in a.needs)
                steps.append(a.call)
            steps.extend(['assert(('+grounded+'));','assert(('+s['goal']+'));'])
            group.append(dict(term=term,body='{\n'+'\n'.join(steps)+'\n}',
                              support=[a.call for a in actions[:1]],source_call=u.call))
        groups.append(group)
    seen = set()
    for level in zip(*groups):
        for v in level:
            if v['body'] not in seen:
                seen.add(v['body'])
                yield v

