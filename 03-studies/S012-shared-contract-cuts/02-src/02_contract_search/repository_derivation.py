"""Bounded AND–OR search over visible repository contracts, with explicit residual leaves."""
from collections import defaultdict
from dataclasses import dataclass
from functools import lru_cache
import re

import premise_join as join

j = join.j


@lru_cache(maxsize=16000)
def key(expression):
    return j.normalized(expression)


@dataclass(frozen=True)
class Limits:
    depth: int = 4
    states: int = 48
    width: int = 6


@dataclass(frozen=True)
class Step:
    # An empty path is a pending assertion. Calls carry the declaration's source file.
    text: str
    file: str = ""


@dataclass(frozen=True)
class Proof:
    steps: tuple = ()

    @property
    def leaves(self):
        return tuple(s.text for s in self.steps if not s.file)

    def then(self, other):
        return Proof(tuple(dict.fromkeys((*self.steps, *other.steps))))

    def render(self):
        return "\n".join(s.text if s.file else f"assert({s.text});" for s in self.steps)


def best(plans, width):
    return sorted(dict.fromkeys(plans), key=lambda p: (len(p.leaves), len(p.steps)))[:width]


class Repository:
    def __init__(self, catalog):
        self.catalog = j.visible_transport.Catalog(catalog)
        self.index = defaultdict(list)
        for d in catalog.rules:
            if d.library:
                continue
            for rule in join.rules(d):
                self.index[j.form(rule.post, rule.variables)[0]].append((rule, rule.post, None))
                # An equality can also prove a goal after rewriting one of its subterms.
                pair = j.p.binary(rule.post, "==") or j.p.binary(rule.post, "<==>")
                if pair:
                    for lhs, rhs in (pair, pair[::-1]):
                        head = j.form(lhs, rule.variables)
                        if len(head) > 1:
                            self.index[head[0]].append((rule, lhs, rhs))


class Search:
    """One target and lexical scope per instance. Memoized edges never cross scopes."""
    def __init__(self, repository, target, scope, limits=Limits(), established=()):
        self.repository, self.target, self.scope, self.limits = repository, target, scope, limits
        self.variables = {**target.params, **dict(scope.bind)}
        entry = [j.fs.text(n) for n in join.atoms(j.clauses(target, "requires"))]
        self.facts = tuple(dict.fromkeys((*entry, *scope.guards, *established)))
        self.known = {key(f) for f in self.facts}
        self.bank = join.table([join.Fact(f) for f in self.facts])
        self.edges = {}
        self.visits = 0

    def applications(self, goal):
        cat = self.repository.catalog
        for pos, term in enumerate(j.subterms(goal)):
            for rule, pattern, rhs in self.repository.index.get(j.form(term)[0], ()):
                if (pos and rhs is None) or not cat.call_owner(rule.decl, self.target):
                    continue
                seed = join.unify(pattern, term, rule.variables, {})
                if seed is None:
                    continue
                bindings = [(seed, ())] if len(seed) == len(rule.variables) else join.joins(rule, seed, self.bank)
                for env, _ in bindings:
                    missing = set(rule.variables) - env.keys()
                    if len(missing) == 1:
                        var, = missing
                        options = [{**env, var: name} for name, ty in self.variables.items()
                                   if ty == rule.decl.params.get(var)]
                    else:
                        options = [] if missing else [env]
                    for mapping in options:
                        try:
                            needs = [j.fs.replace(n, mapping) for n in rule.pre]
                            if rhs is not None:
                                value = j.fs.replace(rhs, mapping)
                                a, b = term.start_byte-goal.start_byte, term.end_byte-goal.start_byte
                                needs.append((goal.text[:a] + b"(" + value.encode() + b")" + goal.text[b:]).decode())
                        except ValueError:
                            continue
                        if any(len(n) > 800 or key(n) == j.form(goal) for n in needs):
                            continue
                        needs = tuple(dict.fromkeys(n for n in needs if key(n) not in self.known))
                        call = join.call(cat, self.target, rule, mapping)
                        yield needs, Step(call, rule.decl.file)

    def expand(self, goal, depth, ancestors):
        shape = key(goal)
        if shape in self.known:
            return [Proof()]
        leaf = Proof((Step(goal),))
        if depth == 0 or shape in ancestors or self.visits >= self.limits.states * self.limits.width:
            return [leaf]
        self.visits += 1
        if shape not in self.edges:
            node = j.parse_formula(goal)
            if node is None or len(self.edges) >= self.limits.states:
                return [leaf]
            options = dict.fromkeys(self.applications(node))
            self.edges[shape] = sorted(options, key=lambda e: (len(e[0]), sum(map(len, e[0]))))[:self.limits.width]
        plans = []
        for needs, step in self.edges[shape]:
            children = [Proof()]
            for need in needs:
                subtree = self.expand(need, depth-1, ancestors | {shape})
                children = best((a.then(b) for a in children for b in subtree), self.limits.width)
            plans.extend(p.then(Proof((step,))) for p in children)
        return [*best(plans, self.limits.width), leaf]

    def plans(self):
        self.visits = 0
        return [p for p in self.expand(self.scope.goal, self.limits.depth, set()) if any(s.file for s in p.steps)]

    def question(self, plan):
        """Only expressions already present at the open leaf or its entry can reach generated code."""
        if len(plan.leaves) != 1:
            return None
        goal, = plan.leaves
        symbols = join.local.words(goal)
        facts = sorted((f for f in self.facts if symbols & join.local.words(f)),
                       key=lambda f: (-len(symbols & join.local.words(f)), len(f)))[:3]
        terms = []
        operators = ["==", "<=", "<", "==>"]
        for expr in (goal, *facts):
            node = j.parse_formula(expr)
            if node is None:
                continue
            for part in j.subterms(node):
                shape = j.form(part)
                if len(shape) == 3 and (shape[0].startswith(".") or shape[0].startswith("call:")):
                    name = shape[0]
                    if re.fullmatch(r"(?:\.|call:)(?:\w+::)*\w+", name) and name not in operators:
                        operators.append(name)
                val = j.fs.text(part)
                if part != node and len(val) <= 130 and val not in terms:
                    terms.append(val)
        terms = terms[:16]
        if len(terms) < 2 or len(goal) + sum(map(len, facts)) > 1250:
            return None
        return dict(goal=goal, facts=facts, terms=terms, operators=operators,
                    variables={v:t for v,t in self.variables.items() if v in join.local.words(" ".join(terms))})

    def refine(self, plan, card, relations):
        """Search each proposed intermediate assertion and then use it at the original leaf."""
        if not isinstance(relations, list):
            return
        for row in relations[:3]:
            if not isinstance(row, list) or len(row) != 3:
                continue
            a, op, b = row
            terms = card["terms"]
            if not isinstance(op, str) or op not in card["operators"] or any(
                    type(i) is not int or not 0 <= i < len(terms) for i in (a, b)) or a == b:
                continue
            if op.startswith("."):
                relation = f"({terms[a]}){op}({terms[b]})"
            elif op.startswith("call:"):
                relation = f"{op[5:]}({terms[a]}, {terms[b]})"
            else:
                relation = f"({terms[a]}) {op} ({terms[b]})"
            if key(relation) in self.known or key(relation) == key(card["goal"]):
                continue
            self.visits = 0
            consumer = Search(self.repository, self.target, self.scope, self.limits, established=(relation,))
            consumers = consumer.expand(card["goal"], self.limits.depth, set())
            producers = self.expand(relation, self.limits.depth, set())
            for bridge in best((a.then(Proof((Step(relation),))).then(b)
                                for a in producers for b in consumers), self.limits.width):
                steps = []
                for step in plan.steps:
                    if not step.file and step.text == card["goal"]:
                        steps.extend(bridge.steps)
                    steps.append(step)
                yield Proof(tuple(dict.fromkeys(steps)))

