"""Instantiate quantified contracts at paths related by a model-proposed index composition."""
from dataclasses import dataclass
from itertools import product
import json
import re

import quantified_boundary as boundary
import scoped_receiver as receiver

a, p, fs = boundary.a, boundary.p, boundary.fs


@dataclass
class Path:
    frame: object
    state: str
    method: str
    indices: tuple
    index_type: str
    state_type: str
    equality: str
    operators: tuple
    prompt: str
    cat: object


def path_in(node):
    parts = []
    while (app := a.rec.induction.spec_application(p.unwrap(node))) and app[2] and len(app[1]) == 2:
        name, (node, index), _ = app
        if parts and name != parts[0][0]:
            return None
        parts.append((name, fs.text(index)))
    if len(parts) >= 2 and p.unwrap(node).type == "identifier":
        return fs.text(p.unwrap(node)), parts[0][0], tuple(i for _, i in reversed(parts))


def equality_rule(cat, target, ty):
    for d in cat.rules:
        if d.library or d is target or d.result or len(d.params) != 2 or "self" in d.params:
            continue
        if not all(receiver.prior.nominal(v) == receiver.prior.nominal(ty) for v in d.params.values()):
            continue
        args = list(d.params)
        for post in a.j.clauses(d, "ensures"):
            sides = p.binary(post, "==")
            if sides and set(map(fs.text, sides)) == set(args):
                path = a.path(cat, d, target)
                if path:
                    return path
    return ""


def find(cat, target):
    frames = a.frames(cat, target)
    visible = a.j.visible_transport.Catalog(cat)
    for f in frames:
        try:
            b = boundary.focused(visible, target, f)
        except (ValueError, RecursionError):
            continue
        if not b or not (root := fs.node(b.goal)):
            continue
        for node, _ in a.applications(root):
            if not (path := path_in(node)):
                continue
            state, name, indices = path
            state_type = b.scope.get(state, "")
            index_type = b.scope.get(indices[0], "")
            if not state_type or not index_type or any(b.scope.get(i) != index_type for i in indices):
                continue
            defs = [d for d in cat.byname.get(name, ()) if not d.library and d.mode == "spec"
                    and len(d.params) == 2 and "self" in d.params and p.arg(d.node, "body") is not None
                    and receiver.prior.nominal(d.owner) == receiver.prior.nominal(state_type)
                    and (d.result == "Self" or receiver.prior.nominal(d.result) == receiver.prior.nominal(state_type))
                    and (d.module == target.module or (d.public and visible.call_owner(d, target)
                         and re.search(r"\bopen\b", a.header(d).split("spec fn")[0])))]
            if len(defs) != 1:
                continue
            d = defs[0]
            body = p.arg(d.node, "body")
            if len(body.text) > 1100:
                continue
            ops = a.distinct(fs.text(op) for n in p.rep.walk(body) if n.type == "binary_expression"
                             and (op := p.arg(n, "operator")) is not None
                             and fs.text(op) in ("+", "-", "*", "%", "/", "&", "|", "^"))
            prompt = (f"Given the Verus spec {a.header(d)} {fs.text(body)}, compose two indices of type {index_type}. "
                      f"For state x choose an expression in u and v so x.{name}(u).{name}(v) == x.{name}(expression). "
                      'Return one JSON object {"index":"expression"}.')
            return Path(b, state, name, indices, index_type, state_type, equality_rule(visible, target, state_type),
                        tuple(ops), prompt, visible)
    return None


def model_index(text):
    decoder = json.JSONDecoder()
    for match in re.finditer(r'\{\s*"index"\s*:', text):
        try:
            obj, _ = decoder.raw_decode(text[match.start():])
        except ValueError:
            continue
        val = obj.get("index")
        if isinstance(val, str) and receiver.prior.safe_formula(val) and {"u", "v"} <= a.words(val):
            return val
    return None


def compositions(indices, template):
    if len(indices) == 1:
        return list(indices)
    if len(indices) > 5:
        return []
    out = []
    for i in range(1, len(indices)):
        for u, v in product(compositions(indices[:i], template), compositions(indices[i:], template)):
            out.append(boundary.subst(template, {"u": u, "v": v}))
    return a.distinct(out)


def observations(path, flat):
    def apply(x, i):
        return f"({x}).{path.method}({i})"
    nested = path.state
    steps = [nested]
    for i in path.indices:
        nested = apply(nested, i)
        steps.append(nested)
    direct = apply(path.state, flat)
    return nested, direct, {path.state_type: a.distinct([nested, direct, *steps]),
                            path.index_type: a.distinct([flat, *reversed(path.indices)])}


def instances(path, terms):
    b = path.frame
    # These facts are in scope at the innermost observer, including the chosen witness.
    seeds = a.distinct([*b.frame.facts, *b.facts, *b.context])
    out = []
    for seed in seeds:
        if len(seed) > 700:
            continue
        focus = fs.Focus(path.cat, b.frame.target)
        focus.used.update(b.scope)
        shape = focus.shape(seed)
        if shape["kind"] != "forall":
            continue

        def specialize(node, env, guards, depth):
            if depth == 4 or len(out) >= 100:
                return
            if node["kind"] == "forall":
                keys = list(node["bind"])
                domains = [terms.get(node["bind"][k], []) for k in keys]
                if not all(domains):
                    return
                for vals in product(*domains):
                    mapping = dict(env, **dict(zip(keys, vals)))
                    child = node["child"]
                    fact = boundary.subst(child["expr"], mapping)
                    if len(fact) <= 650:
                        guarded = " && ".join(f"({g})" for g in guards)
                        out.append(f"({guarded}) ==> ({fact})" if guarded else fact)
                        specialize(child, mapping, guards, depth + 1)
            elif node["kind"] == "implies":
                specialize(node["child"], env, [*guards, boundary.subst(node["guard"], env)], depth + 1)
        specialize(shape, {}, [], 0)
    return a.distinct(out)


def bodies(path, templates):
    if not path:
        return []
    plans = []
    for template in templates:
        for flat in compositions(path.indices, template):
            nested, direct, terms = observations(path, flat)
            equality = f"{nested} == {direct}"
            try:
                facts = instances(path, terms)
            except ValueError:
                facts = []
            focused = [v for v in facts if path.frame.goal.split(".")[0] in v or flat in v]
            support = ["\n".join(boundary.claim(v) for v in group) for group in (focused, [], facts)]
            for join in a.distinct([path.equality + f"({nested}, {direct});" if path.equality else "", boundary.claim(equality)]):
                if join:
                    plans.extend(boundary.compile(path.frame, join + "\n" + block, False) for block in support)
    return a.distinct(plans)


def static_templates(path):
    return a.distinct([*(f"{u} {op} {v}" for op in path.operators for u, v in (("u", "v"), ("v", "u"))), "u", "v"])
