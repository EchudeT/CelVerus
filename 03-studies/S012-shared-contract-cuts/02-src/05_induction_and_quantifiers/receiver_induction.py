"""Compile a public method's recursive step and enumerate observation cuts supplied as formulas."""
from dataclasses import dataclass
from itertools import product
import json
import re

import trigger_preserving_factor as prior

a = prior.first
p, fs = a.p, a.fs


@dataclass
class Step:
    receiver: str
    next_value: str
    guard: str
    metric: str
    reveal: str
    definition: str
    conditions: tuple


@dataclass(frozen=True)
class Relations:
    before: tuple
    after: tuple


def nominal(ty):
    head = ty.strip().split("<", 1)[0]
    return head.split("::")[-1] if re.fullmatch(r"(?:\w+::)*\w+", head) else None


def method_step(cat, f):
    target = f.target
    if target.kind or not all(f.scope.values()):
        return None
    # Local helpers copy the caller's type declarations and where clause verbatim.
    for raw in [f.goal, *f.facts]:
        root = fs.node(raw)
        if root is None:
            continue
        for _, (name, args, method) in a.applications(root):
            if not method:
                continue
            receiver = fs.text(args[0])
            ty = f.scope.get(receiver, "")
            if not (head := nominal(ty)):
                continue
            choices = []
            for d in cat.byname.get(name, ()):
                if d.mode != "spec" or nominal(d.owner) != head or len(d.params) != len(args) or "self" not in d.params:
                    continue
                body = p.arg(d.node, "body")
                if body is None or len(body.text) > 2200 or not p.clause(d.node, "decreases"):
                    continue
                if d.library or d.module != target.module:
                    if not d.public or not re.search(r"\bopen\b", a.header(d).split("spec fn")[0]):
                        continue
                    if not d.library and not cat.call_owner(d, target):
                        continue
                choices.append(d)
            if len(choices) != 1:
                continue
            d = choices[0]
            body = p.arg(d.node, "body")
            env = dict(zip(d.params, map(fs.text, args)))
            try:
                calls = list(a.guarded_calls(body, env))
                metric = a.rec.app.subst(p.clause(d.node, "decreases")[0], env)
                instantiated = a.rec.app.subst(body, env)
            except ValueError:
                continue
            edges = [(values[0], guards) for n, values, is_method, guards in calls
                     if is_method and n == d.name and guards and len(values) == len(args)
                     and values[0] != receiver and values[1:] == list(env.values())[1:]]
            edges = a.distinct(edges)
            if len(edges) != 1 or len(instantiated) > 1800:
                continue
            predecessor, guards = edges[0]
            conditions = a.distinct(g for _, _, _, path in calls
                                    if path[:len(guards)] == guards for g in path[len(guards):])
            reveal = ty.replace("<", "::<", 1) + "::" + name
            return Step(receiver, predecessor, " && ".join(f"({g})" for g in guards), metric,
                        reveal, instantiated, tuple(conditions[:2]))
    return None


def frames(cat, target):
    result = prior.frames(cat, target)
    visible = a.j.visible_transport.Catalog(cat)
    for f in result:
        f.method_step = method_step(visible, f)
    return result


def at_predecessor(raw, step):
    return a.rec.app.subst(fs.node(raw), {step.receiver: step.next_value})


def card(f, anchor=None):
    step = f.method_step
    if step is None or anchor is not None:
        return prior.card(f, anchor)
    lines = [
        'Return JSON {"before": [], "after": []}. Each list holds at most two Verus Boolean expressions.',
        "Within the non-base branch, give the missing observation(s) before or after the induction hypothesis. "
        "The compiler reveals the definition, asserts the observations, and calls the induction helper. "
        "Use extensional equality (=~=) for structural identities when appropriate.",
        "Variables: " + ", ".join(k + ": " + v for k, v in f.scope.items()),
        "Branch: " + step.guard,
        "Given: " + " && ".join("(" + v + ")" for v in f.facts),
        "Definition at these arguments: " + step.definition,
        "Induction hypothesis: " + at_predecessor(f.goal, step),
        "Goal: " + f.goal,
    ]
    return "\n".join(lines), f.post


def safe_formula(raw):
    if not isinstance(raw, str) or len(raw) > 400 or re.search(r"[;{}#]|\b(?:assume|admit|unsafe|external_body)\b", raw):
        return False
    node = fs.node(raw)
    return node is not None and not node.has_error and node.text.decode().strip() == raw.strip() and all(
        n.type not in ("macro_invocation", "assignment_expression", "return_expression", "block")
        for n in p.rep.walk(node))


def pieces(response):
    clean = re.sub(r"^\s*" + chr(96)*3 + r"(?:json)?\s*|\s*" + chr(96)*3 + r"\s*$", "", response).strip()
    if not clean.startswith('{"') and not re.match(r'^\{\s*"(?:before|after)"', clean):
        return prior.pieces(response)
    try:
        obj = json.loads(clean)
        if not isinstance(obj, dict) or set(obj) != {"before", "after"}:
            return []
        if any(not isinstance(v, list) or len(v) > 2 or not all(safe_formula(x) for x in v) for v in obj.values()):
            return []
        return [Relations(tuple(obj["before"]), tuple(obj["after"]))]
    except (ValueError, TypeError):
        return []


def assertion(raw):
    head = prior.quantified_head(raw)
    return head + " }" if head else f"assert({raw});"


def compile_step(f, before, after, extensional):
    step = f.method_step
    target = f.target
    generic = p.arg(target.node, "type_parameters")
    generic = generic.text.decode() if generic is not None else ""
    where = next((n.text.decode() for n in target.node.named_children if n.type == "where_clause"), "")
    params = ", ".join(k + ": " + v for k, v in f.scope.items())
    args = ", ".join(step.next_value if k == step.receiver else k for k in f.scope)
    requires = "requires " + ", ".join(f.facts) + ",\n" if f.facts else ""
    # Verus checks the recursive premises at the call and the conclusion at the helper's exit.
    lines = [f"proof fn {f.name}{generic}({params}) {where}", requires + f"ensures {f.goal},",
             "decreases " + step.metric, "{", "reveal(" + step.reveal + ");", "if " + step.guard + " {"]
    lines.extend(assertion(x) for x in before)
    lines.append(f"{f.name}({args});")
    lines.extend(assertion(x) for x in after)
    lines.append("}")
    if extensional:
        left, right = p.binary(fs.node(f.goal), "==")
        lines.append(assertion(fs.text(left) + " =~= " + fs.text(right)))
    lines.extend(["}", a.wrap(f.bind, f.guards, f.goal, f.name + "(" + ", ".join(f.scope) + ");")])
    return "\n".join(lines)


def options(f, local, anchored, available):
    step = f.method_step
    if step is None:
        return prior.options(f, [x for x in local if isinstance(x, str)], anchored, available)
    legacy, hints = prior.options(f, [], anchored, available)
    ext = (False, True) if p.binary(fs.node(f.goal), "==") else (False,)
    static = [compile_step(f, prefix, (), use_ext)
              for prefix in [(), *((g,) for g in step.conditions)] for use_ext in ext]
    guided = []
    for x in local:
        if not isinstance(x, Relations):
            continue
        # Preserve the model's order within each phase and enumerate its full powerset.
        for i, j in product(range(2**len(x.before)-1, -1, -1), range(2**len(x.after)-1, -1, -1)):
            before = [v for k, v in enumerate(x.before) if i & (1 << k)]
            after = [v for k, v in enumerate(x.after) if j & (1 << k)]
            if before or after:
                guided.extend(compile_step(f, before, after, flag) for flag in ext)
    return a.distinct([*static, *legacy]), a.distinct([*guided, *hints])
