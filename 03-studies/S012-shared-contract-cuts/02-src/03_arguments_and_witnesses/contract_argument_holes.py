"""Partially evaluate proof contracts against a masked caller, leaving one argument for synthesis."""
from collections import defaultdict
from dataclasses import dataclass
from functools import lru_cache
from itertools import islice
import json
import re

import certified_continuation as previous
import substitution_space as syntax

j = previous.join
p = j.p
AMBIENT = {"==", "!=", "==>", "<==>", "&&", "||", "<", ">", "<=", ">=", "=~=", "==="}


@dataclass(frozen=True)
class Scope:
    goal: str
    guards: tuple
    bind: tuple

    def wrap(self, statement):
        guard = " && ".join("("+g+")" for g in self.guards)
        if self.bind:
            q = j.sr.Quant(dict(self.bind), guard, self.goal, ())
            return j.sr.introduced(q, statement)
        if guard:
            return "if "+guard+" {\n"+statement+"\n}"
        return statement


@dataclass
class Match:
    scope: Scope
    decl: object
    path: str
    bound: dict
    hole: str
    post: object
    typed_locals: tuple

    def call(self, value=None):
        bindings = dict(self.bound)
        if self.hole:
            if value is None:
                raise ValueError("missing argument")
            bindings[self.hole] = value
        return self.scope.wrap(j.ct.induction.branch.call_text(
            self.decl.name if "self" in self.decl.params else self.path, self.decl.params, bindings))

    def contract(self):
        mapping = dict(self.bound)
        if self.hole:
            mapping[self.hole] = "HOLE"
        req = [j.fs.replace(x, mapping) for x in j.clauses(self.decl, "requires")]
        return req, j.fs.replace(self.post, mapping)


@lru_cache(maxsize=4096)
def patterns(decl):
    output = []
    for post in j.clauses(decl, "ensures"):
        if len(post.text) > 1400:
            continue
        for n in j.subterms(post):
            shape = j.form(n, decl.params)
            if len(shape) < 2 or shape[0] in AMBIENT:
                continue
            if not any(t[0].startswith("$") for t in j.ct.w.walkterm(shape)):
                continue
            output.append((shape, post))
    return output


def index(declarations):
    by_head = defaultdict(list)
    for d in declarations:
        if d.result or not 1 <= len(d.params) <= 6:
            continue
        for shape, post in patterns(d):
            by_head[shape[0]].append((shape, d, post))
    return by_head


@lru_cache(maxsize=1)
def library_index(declarations):
    return index(declarations)


def scopes(target):
    for post in j.clauses(target, "ensures"):
        for bound, guards, atom in j.split(post):
            if bound.keys() & target.params.keys():
                continue
            yield Scope(j.fs.text(atom), tuple(map(j.fs.text, guards)), tuple(bound.items())), atom, guards


def build(catalog, target):
    cat = j.visible_transport.Catalog(catalog)
    library = library_index(tuple(d for d in cat.rules if d.library))
    local = index(d for d in cat.rules if not d.library and d is not target and cat.call_owner(d, target))
    givens = j.clauses(target, "requires")
    proposals = {}
    for scope, goal, guards in islice(scopes(target), 8):
        env = {**target.params, **dict(scope.bind)}
        for order, root in enumerate((goal, *guards, *givens)):
            for node in j.subterms(root):
                actual = j.form(node)
                if len(actual) < 2:
                    continue
                for entries in (library.get(actual[0], ()), local.get(actual[0], ())):
                    for pattern, d, post in entries:
                        subst = {}
                        if not j.ct.w.unify(pattern, actual, subst):
                            continue
                        missing = [v for v in d.params if v not in subst]
                        if len(missing) > 1:
                            continue
                        texts = {j.form(n): j.fs.text(n) for n in j.subterms(node)}
                        if any(v not in texts for v in subst.values()):
                            continue
                        mapped = {k: texts[v] for k,v in subst.items()}
                        if any(v in env and not syntax.compatible(d.params[k], env[v], d)
                               for k,v in mapped.items()):
                            continue
                        hole = next(iter(missing), "")
                        choices = tuple(v for v,t in env.items() if hole and syntax.compatible(d.params[hole], t, d))
                        path = cat.call_owner(d, target)
                        m = Match(scope, d, path, mapped, hole, post, choices)
                        try:
                            req, fact = m.contract()
                        except ValueError:
                            continue
                        if len(fact) + sum(map(len,req)) > 850:
                            continue
                        # Source positions resolve ties; task labels and proof names never break them.
                        score = (order != 0, -sum(1 for x in j.ct.w.walkterm(pattern) if len(x)>1),
                                 len(entries), len(req), -len(mapped), d.file, d.line, node.start_byte)
                        key = (scope, d, tuple(mapped.items()), post.start_byte)
                        if key not in proposals or score < proposals[key][0]:
                            proposals[key] = score, m
    ordered = [v for _,v in sorted(proposals.values(), key=lambda pair:pair[0])]
    # Reserve independent capacity for complete and incomplete bindings.
    def take(hole, limit):
        result, seen = [], set()
        for m in ordered:
            if bool(m.hole) != hole:
                continue
            key = (m.scope, m.path, tuple(m.bound.items()), m.hole)
            if key not in seen:
                seen.add(key)
                result.append(m)
            if len(result) == limit:
                break
        return result
    return take(False, 6), take(True, 6)


def defaults(complete, holes):
    bodies = [m.call() for m in complete]
    # Interleave defaults across holes before spending a second check on the same schema.
    for i in range(2):
        bodies.extend(m.call(m.typed_locals[i]) for m in holes if len(m.typed_locals)>i)
    return list(dict.fromkeys(bodies))[:12]


def question(target, match):
    givens = list(match.scope.guards) + [j.fs.text(x) for x in j.clauses(target, "requires")]
    needs, fact = match.contract()
    words = previous.syntax.words(match.scope.goal+" "+fact+" "+" ".join(needs))
    relevant = sorted(enumerate(givens), key=lambda v:(-len(words & previous.syntax.words(v[1])),v[0]))
    env = {**target.params, **dict(match.scope.bind)}
    parts = ["Fill one argument in a Verus lemma application. Return a JSON array of up to three "
             "local expressions for HOLE. Use only the listed scope and operations. Return [] if none.",
             "Goal "+match.scope.goal, "Hole type "+match.decl.params[match.hole],
             "Locals "+", ".join(k+": "+v for k,v in env.items()), "Lemma yields "+fact,
             *("Lemma needs "+x for x in needs)]
    if sum(map(len,parts))>2450:
        return None
    for _,g in relevant[:3]:
        if sum(map(len,parts))+len(g)<2420:
            parts.append("Given "+g)
    return "\n".join(parts)


def values(answer, prompt):
    txt = re.sub(r"^```(?:json)?\s*|\s*```$", "", answer.strip(), flags=re.I)
    try:
        vals = json.loads(txt)
    except ValueError:
        return []
    if not isinstance(vals, list):
        return []
    allowed = previous.syntax.words(prompt) | {"as","int","nat","true","false"}
    result = []
    for v in vals[:3]:
        if not isinstance(v,str) or len(v)>220 or any(t in v for t in (";", "{", "}", "!", "#", "//", "/*")):
            continue
        if previous.syntax.words(v) <= allowed and previous.syntax.expression(v):
            result.append(v)
    return list(dict.fromkeys(result))
