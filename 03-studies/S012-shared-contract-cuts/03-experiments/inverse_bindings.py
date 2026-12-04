"""Complete partial lemma applications by matching contract conclusions to scoped proof obligations."""
from collections import defaultdict
from functools import lru_cache
from itertools import islice, product
import re

import obligation_factors as factors
import observer_laws as laws
import witness_index as terms

p = factors.p


def pattern(n, variables):
    n = p.unwrap(n)
    if n.type == 'binary_expression':
        op = p.arg(n, 'operator')
        if op is not None:
            head = p.txt(op)
            return (head, pattern(p.arg(n, 'left'), variables), pattern(p.arg(n, 'right'), variables))
    return terms.term(n, variables)


@lru_cache(maxsize=8192)
def conclusions(decl):
    results = []
    for n in factors.clauses(decl, 'ensures'):
        if len(n.text) > 1600:
            continue
        ast = factors.fs.node(factors.clean(p.txt(n)))
        if ast is not None:
            results.extend(atoms(pattern(ast, decl.params)))
    return tuple(results)


def atoms(tree):
    if tree[0] == '&&':
        for child in tree[1:]:
            yield from atoms(child)
    else:
        yield tree


def concrete(term):
    return len(term) > 1 and not term[0].startswith('opaque:')


def views(term):
    # Equalities can be used in either direction. Native checking decides the relation itself.
    yield term
    if term[0] in ('==', '===', '=~=', '<==>') and len(term) == 3:
        yield (term[0], term[2], term[1])


def suggestions(answer, fac):
    """Only exact-prompt selections are supplied by the caller. Keep a lemma ID independently of arity."""
    selected = []
    if not answer:
        return selected
    from substitution_space import payload
    response = answer.get('response', {})
    if response.get('status') != 'completed' or response.get('returned_model') != 'glm-5.3-flash':
        return selected
    data = payload(response.get('text', ''))
    if not isinstance(data, dict) or not isinstance(data.get('plans'), list):
        return selected
    displayed = {int(i) for i in re.findall(r'^L(\d+) ', answer['question'], re.M)}
    for plan in data['plans'][:2]:
        if not isinstance(plan, dict) or not isinstance(plan.get('U'), list):
            continue
        for pair in plan['U'][:3]:
            if not isinstance(pair, list) or len(pair) != 2:
                continue
            idx = factors.focused.joins.number(pair[0], 'L', len(fac['calls']))
            if idx in displayed:
                selected.append(fac['calls'][idx]['path'])
    return list(dict.fromkeys(selected))


class Contracts:
    def __init__(self, cat, target):
        self.exact = defaultdict(list)
        self.paths = {}
        for d in cat.decls:
            if d is target or d.mode != 'proof' or d.result or len(d.params) > 8:
                continue
            path = laws.std_path(cat, d) if d.library else cat.call_owner(d, target)
            if not path:
                continue
            post = tuple(v for v in conclusions(d) if concrete(v))
            if post:
                self.paths.setdefault(path, []).append((d, post))
                for node in post:
                    self.exact[node[0]].append((path, d, node))

    def match(self, goal, scope, selected=(), width=4):
        ast = factors.fs.node(factors.clean(goal))
        if ast is None:
            return []
        query = pattern(ast, ())
        proposals = {}
        def add(path, decl, form, actual, exact):
            env = {}
            if not terms.unify(form, actual, env):
                return
            choices = []
            for k, ty in decl.params.items():
                if k in env:
                    raw = terms.show(env[k])
                    if raw in scope and not laws.compatible(ty, scope[raw], decl) and ty != scope[raw]:
                        # A single generic type may stand for a compound type.
                        if ty not in decl.generics and ty != 'Self':
                            return
                    choices.append([raw])
                else:
                    opts = [v for v, vt in scope.items() if ty == vt or laws.compatible(ty, vt, decl)]
                    if not opts:
                        return
                    choices.append(sorted(opts, key=lambda v: (v != k, len(v), v))[:2])
            for args in islice(product(*choices), 4):
                binding = dict(zip(decl.params, args))
                call = ('(' + binding['self'] + ').' + decl.name + '(' + ', '.join(args[1:]) + ');'
                        if 'self' in binding else path + '(' + ', '.join(args) + ');')
                try:
                    guards = [factors.clean(factors.fs.replace(n, binding)) for n in factors.clauses(decl, 'requires')]
                except ValueError:
                    continue
                if any(len(g) > 780 for g in guards):
                    continue
                rank = (int(exact), int(path in selected), len(env), terms.weight(form), -len(guards), -len(call))
                if call not in proposals or rank > proposals[call][0]:
                    proposals[call] = (rank, dict(path=path, call=call, guards=guards, exact=exact))
        for v in views(query):
            for path, decl, post in self.exact.get(v[0], ()):
                add(path, decl, post, v, True)
        actuals = [x for x in terms.walkterm(query) if concrete(x)]
        for path in selected:
            for decl, post in self.paths.get(path, ()):
                for root in post:
                    for part in terms.walkterm(root):
                        if concrete(part):
                            for actual in actuals:
                                if actual[0] == part[0]:
                                    add(path, decl, part, actual, False)
        return [v for _, v in sorted(proposals.values(), key=lambda x: (x[0], x[1]['call']), reverse=True)[:width]]


def guarded(route):
    call = route['call']
    if route['guards']:
        return 'if ' + factors.conjunction(route['guards']) + ' { ' + call + ' }'
    return call


def derivations(index, scope, fac, answer):
    """Build a width-bounded proof forest, with one backward expansion of each producer's premises."""
    chosen = suggestions(answer, fac)
    roots = [(fac['goal'], None)]
    for plan in (answer or {}).get('plans', []):
        for cut in plan['facts']:
            if cut not in [child for _, child in roots]:
                roots.append((cut['goal'], cut))
    families = []
    for goal, cut in roots[:7]:
        env = {**scope, **(cut['bind'] if cut else {})}
        for edge in index.match(goal, env, chosen):
            inner = [edge['call'], guarded(edge)]
            parents = []
            for guard in edge['guards'][:4]:
                for parent in index.match(guard, env, width=2):
                    if parent['call'] != edge['call']:
                        parents.append(guarded(parent))
            if parents:
                inner.insert(0, '\n'.join(dict.fromkeys([*parents, edge['call']])))
            family = [factors.wrap(cut, code) if cut else code for code in dict.fromkeys(inner)]
            families.append(family)
    # Allocate the first slots across independent relations before spending another on one guard.
    packets = []
    for rank in range(max(map(len, families), default=0)):
        for family in families:
            if rank < len(family) and family[rank] not in packets:
                packets.append(family[rank])
    return packets
