"""Rank repository and standard-library contracts and ground them at a local proof scope."""
from collections import Counter
from functools import lru_cache
from itertools import islice, product
import re

import path_induction as p
import witness_index as w
from scoped_relations import render
from system_contracts import clauses, clean

COLLECTIONS = {'Seq', 'Set', 'Map', 'ISet', 'IMap', 'Multiset'}


def outer_type(text):
    return re.sub(r'\s+', '', text).lstrip('&').split('<')[0].split('::')[-1]


@lru_cache(maxsize=8192)
def features(node):
    """Position-labelled operator pairs distinguish e.g. filter(s).len from s.filter(p).contains."""
    found = set()

    def visit(n):
        if n.type == 'call_expression':
            fn = p.arg(n, 'function')
            args = list(p.arg(n, 'arguments').named_children)
            if fn.type == 'field_expression':
                head = w.flat(p.arg(fn, 'field'))
                args.insert(0, p.arg(fn, 'value'))
            else:
                head = w.flat(fn).split('::<')[0].split('::')[-1]
        elif n.type in ('binary_expression', 'index_expression', 'field_expression'):
            head = ('[]' if n.type == 'index_expression' else w.flat(p.arg(n, 'field'))
                    if n.type == 'field_expression' else w.flat(p.arg(n, 'operator')))
            args = n.named_children
        else:
            nested = [visit(c) for c in n.named_children]
            return nested[-1] if n.type in ('parenthesized_expression', 'trigger_expression') and nested else ''
        if head:
            found.add(head)
        for i, a in enumerate(args):
            child = visit(a)
            if head and child:
                found.add((head, i, child))
        return head

    visit(node)
    return found


@lru_cache(maxsize=8192)
def profile(d):
    posts = clauses(d, 'ensures')
    pre = clauses(d, 'requires')
    return (set().union(*(features(n) for n in posts)),
            set().union(*(features(n) for n in pre)), posts)


def std_path(cat, d):
    if not d.public or d.kind == 'trait_item':
        return None
    if d.kind:
        base = outer_type(d.owner)
        if base not in COLLECTIONS:
            return None
        return 'vstd::prelude::' + base + '::' + d.name
    if all(d.module[:i] in cat.library_modules for i in range(1, len(d.module)+1)):
        return 'vstd::' + '::'.join((*d.module, d.name))
    return None


def compatible(expected, ty, d):
    expected = expected.replace('Self', d.owner)
    left = re.findall(r'\w+|[^\w\s]', expected)
    right = re.findall(r'\w+|[^\w\s]', ty)
    generic = set(d.generics) | set(re.findall(r'\b[A-Z]\b', d.owner))
    env = {}
    if len(left) != len(right):
        return False
    for a, b in zip(left, right):
        if a in generic:
            if env.setdefault(a, b) != b:
                return False
        elif a != b:
            return False
    return True


def close_rule(cat, t, d, env):
    path = std_path(cat, d) if d.library else cat.call_owner(d, t)
    if not path:
        return []
    variants = []
    if any(c.type=='broadcast' or (c.type=='function_modifiers' and b'broadcast' in c.text)
           for c in d.node.children):
        variants.append('broadcast use ' + path + ';')
    if d.result or len(d.params) > 6:
        return variants
    choices = []
    for k, ty in d.params.items():
        opts = [v for v, vt in env.items() if (vt == ty and not d.library) or compatible(ty, vt, d)]
        if not opts:
            return variants
        opts.sort(key=lambda v: (v != k, len(v), v))
        choices.append(opts[:2])
    for values in islice(product(*choices), 4):
        bindings = dict(zip(d.params, values))
        if 'self' in d.params:
            call = '(' + bindings['self'] + ').' + d.name + '(' + ', '.join(values[1:]) + ');'
        else:
            call = path + '(' + ', '.join(values) + ');'
        try:
            cond = [render(n, bindings) for n in clauses(d, 'requires')]
        except ValueError:
            continue
        guarded = 'if ' + ' && '.join('(' + c + ')' for c in cond) + ' { ' + call + ' }' if cond else call
        if len(guarded) <= 900:
            variants.append(guarded)
    return list(dict.fromkeys(variants))


def ranked_rules(cat, t, env, target_nodes, extra, limit=8):
    core = set().union(*(features(n) for n in target_nodes))
    supporting = set().union(*(features(n) for n in extra))
    pool = []
    frequency = Counter()
    for d in cat.decls:
        if d.mode != 'proof' or d is t or (d.library and not d.public):
            continue
        post, pre, nodes = profile(d)
        overlap = post & (core | supporting)
        if not overlap or not nodes:
            continue
        if d.library and d.kind and outer_type(d.owner) not in {outer_type(v) for v in env.values()}:
            continue
        pool.append((d, post, pre, nodes))
        frequency.update(post)
    def importance(key):
        return (4 if isinstance(key, tuple) else 1) / (1 + frequency[key]) ** .5
    ranked = []
    for d, post, pre, nodes in pool:
        overlap = post & core
        evidence = sum(importance(x) for x in sorted(overlap, key=str))
        score = 4 * evidence + sum(importance(x) for x in sorted((post | pre) & supporting, key=str))
        if not score:
            continue
        ranked.append((-score, d.key, d, nodes))
    rules = []
    for _, _, d, nodes in sorted(ranked, key=lambda x: x[:2]):
        opts = close_rule(cat, t, d, env)
        if opts:
            hint = max(nodes, key=lambda n: (sum(importance(x) for x in sorted(features(n) & core, key=str)), -len(n.text)))
            rules.append(dict(name=d.key, fact=clean(p.txt(hint)), options=opts))
            if len(rules) == limit:
                break
    return rules
