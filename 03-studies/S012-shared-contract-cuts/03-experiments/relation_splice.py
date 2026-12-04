"""A cut proposed inside one proof state is an input relation to the next contract join."""
from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations, product
import re

import contract_transport as ct
import local_cut_search as safe
import visible_transport
from substitution_space import parse_formula

p, fs, sr = ct.p, ct.fs, ct.sr
clauses = ct.clauses


def form(node, variables=()):
    n = p.unwrap(node)
    raw = fs.text(n)
    children = []
    if n.type == 'call_expression':
        fn = p.arg(n, 'function')
        _, args = p.call(n)
        if fn.type == 'field_expression':
            head = '.' + fs.text(p.arg(fn, 'field'))
            children = [p.arg(fn, 'value'), *args]
        else:
            head = 'call:' + re.sub(r'\s+', '', fs.text(fn))
            children = args
    elif n.type == 'binary_expression':
        head = fs.text(p.arg(n, 'operator'))
        children = [p.arg(n, 'left'), p.arg(n, 'right')]
    elif n.type == 'type_cast_expression':
        head = 'as:' + fs.text(p.arg(n, 'type'))
        children = [p.arg(n, 'value')]
    elif n.type == 'field_expression':
        head = 'field:' + fs.text(p.arg(n, 'field'))
        children = [p.arg(n, 'value')]
    elif n.type == 'index_expression':
        head, children = '[]', n.named_children
    else:
        return (('$' if raw in variables else '') + raw,)
    return (head, *(form(c, variables) for c in children))


def subterms(n):
    n = p.unwrap(n)
    yield n
    if n.type in sr.BINDERS | {'block', 'if_expression', 'match_expression'}:
        return
    if n.type == 'call_expression':
        fn = p.arg(n, 'function')
        if fn.type == 'field_expression':
            yield from subterms(p.arg(fn, 'value'))
        for arg in p.call(n)[1]:
            yield from subterms(arg)
    elif n.type in ('binary_expression', 'type_cast_expression', 'field_expression', 'index_expression'):
        for c in n.named_children:
            if c.type not in ('field_identifier', 'primitive_type', 'type_identifier'):
                yield from subterms(c)


def split(n, bind=None, guards=()):
    """Open only positive Horn heads, preserving every antecedent and binder."""
    bind = bind or {}
    n = p.unwrap(n)
    if n.type == 'quantifier_expression' and n.text.lstrip().startswith(b'forall'):
        params = next((c for c in n.named_children if c.type == 'closure_parameters'), None)
        names = sr.parameters(params) if params else {}
        if names and not (names.keys() & bind.keys()):
            yield from split(p.arg(n, 'body'), {**bind, **names}, guards)
    elif (sides := p.binary(n, '==>')):
        yield from split(sides[1], bind, (*guards, sides[0]))
    else:
        for atom in ct.induction.conjuncts(n):
            if atom != n:
                yield from split(atom, bind, guards)
            else:
                yield bind, guards, atom


@dataclass(frozen=True)
class Instance:
    call: str
    fact: str
    needs: tuple


class Index:
    def __init__(self, catalog, target, render=fs.replace):
        self.cat = catalog
        self.target = target
        self.render = render
        self.rows = []
        self.by_head = defaultdict(list)
        for d in catalog.rules:
            if d.library or d is target or d.result or len(d.params) > 5:
                continue
            path = catalog.call_owner(d, target)
            if not path:
                continue
            pre = clauses(d, 'requires')
            for post in clauses(d, 'ensures'):
                if len(post.text) > 2400:
                    continue
                for bound, guards, atom in split(post):
                    if bound.keys() & d.params.keys():
                        continue
                    variables = {**d.params, **bound}
                    needed = set(d.params) | (bound.keys() & sr.words(' '.join(map(fs.text, [atom, *guards]))))
                    patterns = set()
                    for n in (atom, *guards, *pre):
                        if len(n.text) <= 1600:
                            patterns.update(form(k, variables) for k in subterms(n))
                    rid = len(self.rows)
                    self.rows.append((d, path, needed, atom, (*pre, *guards), variables))
                    for pat in sorted(patterns, key=str):
                        if len(pat) > 1 or pat[0].startswith('call:'):
                            self.by_head[pat[0]].append((rid, pat))

    def match(self, query, context, env):
        # Substitutions from the current cut and in-scope facts share one natural join.
        q = parse_formula(query)
        if q is None:
            return []
        terms = {}
        seeds = defaultdict(dict)
        rows = [(q, True), *((v, False) for x in context if (v := parse_formula(x)) is not None)]
        for root, primary in rows:
            for n in subterms(root):
                actual = form(n)
                terms[actual] = fs.text(n)
                for rid, pat in self.by_head.get(actual[0], ()):
                    bindings = {}
                    if ct.w.unify(pat, actual, bindings):
                        weight = min(24, ct.w.weight(actual)) + 7 * (n == root) + 3 * primary
                        pair = tuple(sorted(bindings.items()))
                        seeds[rid][pair] = max(weight, seeds[rid].get(pair, 0))
        ranked = {}
        for rid, parts in seeds.items():
            d, path, needed, atom, pres, variables = self.rows[rid]
            top = sorted(parts, key=lambda x: (-parts[x], -len(x), x))[:12]
            joined = dict((k, parts[k]) for k in top)
            for a, b in combinations(top, 2):
                m = dict(a)
                if all(k not in m or m[k] == v for k, v in b):
                    key = tuple(sorted({**m, **dict(b)}.items()))
                    joined.setdefault(key, max(parts[a], parts[b]))
            for key, score in sorted(joined.items(), key=lambda x: (-x[1], -len(x[0]), x[0]))[:24]:
                if any(v not in terms for _, v in key):
                    continue
                mapping = {k: terms[v] for k, v in key}
                missing = sorted(needed - mapping.keys())
                if len(missing) > 2:
                    continue
                choices = [[v for v in env if env[v] and env[v] == variables[k]][:3] for k in missing]
                for vals in product(*choices):
                    args = {**mapping, **dict(zip(missing, vals))}
                    if any(v in env and variables[k] and env[v] and variables[k] != env[v]
                           and not d.generics and variables[k] != 'Self' for k, v in args.items()):
                        continue
                    try:
                        fact = self.render(atom, args)
                        needs = tuple(self.render(a, args) for a in pres)
                    except ValueError:
                        continue
                    if len(fact) > 450 or any(len(x) > 650 for x in needs):
                        continue
                    call = ct.induction.branch.call_text(d.name if 'self' in d.params else path, d.params, args)
                    action = Instance(call, fact, needs)
                    score2 = score - 3 * len(missing) - len(needs)
                    ranked[action] = max(score2, ranked.get(action, -100))
        wanted = form(q)
        target_terms = {form(n) for n in subterms(q)}
        known = {form(n) for n, main in rows if not main}

        def priority(pair):
            a, score = pair
            n = parse_formula(a.fact)
            if n is None:
                return (-1000, 0, a.call)
            result = form(n)
            overlap = {form(c) for c in subterms(n)} & target_terms
            relevance = sum(min(8, ct.w.weight(t)) for t in overlap if len(t) > 1 or t[0].startswith('call:'))
            missing = sum(form(v) not in known for s in a.needs if (v := parse_formula(s)) is not None)
            return (-(100 * (result == wanted) + min(35, relevance) + score - 3 * missing), len(a.fact), a.call)
        return [a for a, _ in sorted(ranked.items(), key=priority)[:12] if parse_formula(a.fact) is not None]


def normalized(raw):
    n = parse_formula(raw)
    return form(n) if n is not None else (raw,)


def unique(rows):
    return list(dict.fromkeys(rows))


def build(cat, target):
    if not target or target.mode != 'proof' or target.result:
        return None
    cat = cat if isinstance(cat, visible_transport.Catalog) else visible_transport.Catalog(cat)
    index = Index(cat, target)
    givens = [fs.text(n) for pre in clauses(target, 'requires') for n in ct.induction.conjuncts(pre)]
    options = []
    for post in clauses(target, 'ensures'):
        for bind, guards, atom in split(post):
            if bind.keys() & target.params.keys() or len(atom.text) > 550:
                continue
            goal = fs.text(atom)
            facts = unique([*map(fs.text, guards), *givens])
            facts.sort(key=lambda x: (-len(sr.words(x) & sr.words(goal)), len(x)))
            facts = [x for x in facts if len(x) <= 440][:4]
            env = {**target.params, **bind}
            first = index.match(goal, facts, env)
            if not first:
                continue
            finish = next((a for a in first if normalized(a.fact) == normalized(goal) and a.needs), None)
            gap = min(finish.needs, key=len) if finish else goal
            if len(gap) > 450:
                continue
            sources = [a for a in index.match(gap, facts, env) if a != finish]
            if not sources:
                continue
            near = sources[0]
            related = [a for a in index.match(near.fact, facts, env) if a.call != near.call]
            hints = unique([near.fact, *(a.fact for a in related[:1]), *(a.fact for a in sources[1:2])])
            hints = [s for s in hints if len(s) <= 240 and normalized(s) != normalized(gap)][:2]
            if not hints:
                continue
            lines = ['Supply up to two alternative intermediate Boolean expressions. A repository prover will match contracts to your expression and then finish the local goal. Return JSON {"cuts":["expression"]}. Use only the shown vocabulary.',
                     'Goal: ' + gap]
            shown_facts = [s for s in facts if len(s) <= 260][:2]
            lines.extend('Given: ' + s for s in shown_facts)
            lines.extend('Reachable contract conclusion (may require premises): ' + s for s in hints)
            names = sr.words(' '.join([gap, *shown_facts, *hints]))
            lines.append('Locals: ' + ', '.join(k + (': ' + v if v else '') for k, v in env.items() if k in names))
            prompt = '\n'.join(lines)
            if len(prompt) > 1350:
                continue
            options.append(dict(index=index, env=env, facts=facts, goal=goal, gap=gap,
                                bind=bind, guards=list(map(fs.text, guards)), finish=finish,
                                hints=hints, vocab=sr.words(' '.join([gap, *shown_facts, *hints, lines[-1]])),
                                before=sources, prompt=prompt))
    return min(options, key=lambda s: (not s['finish'], len(s['prompt']))) if options else None


def decode(state, reply):
    if not isinstance(reply, dict) or not isinstance(reply.get('cuts'), list):
        return []
    out = []
    for x in reply['cuts'][:2]:
        if not (x := safe.expr(x)) or len(x) > 240:
            continue
        if sr.words(x) - state['vocab'] - {'as','int','nat','true','false'}:
            continue
        if normalized(x) != normalized(state['gap']):
            out.append(x)
    return unique(out)


def plans(state, cuts, frozen=False):
    index, env, facts = (state[k] for k in ('index','env','facts'))
    by_cut = []
    for cut in cuts:
        producers = state['before'] if frozen else index.match(cut, facts, env)
        consumers = state['before'] if frozen else index.match(state['gap'], [cut, *facts], env)
        # Look for a postcondition on either side, or for a premise discharged by C.
        next_calls = [a for a in consumers if any(normalized(v) == normalized(cut) for v in a.needs)]
        support = unique(a.call for a in producers if a != state['finish'])
        variant = []
        for size in (1, 2):
            calls = support[:size]
            right = [a.call for a in next_calls[:1]]
            if state['finish']:
                right.append(state['finish'].call)
            right = [s for s in unique(right) if s not in calls]
            steps = [*calls, 'assert((' + cut + '));', *right]
            inner = '\n'.join(steps)
            if state['bind']:
                inner = sr.introduced(sr.Quant(state['bind'], ' && '.join('('+s+')' for s in state['guards']), state['goal'], ()), inner)
            elif state['guards']:
                inner = 'if ' + ' && '.join('('+s+')' for s in state['guards']) + ' {\n' + inner + '\n}'
            variant.append(dict(body='{\n' + inner + '\n}', cut=cut, before=calls, after=right))
        by_cut.append(variant)
    seen = set()
    for batch in zip(*by_cut):
        for v in batch:
            if v['body'] not in seen:
                seen.add(v['body'])
                yield v

