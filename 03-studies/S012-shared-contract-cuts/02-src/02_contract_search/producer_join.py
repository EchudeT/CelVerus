"""Join a callee premise with contracts of the operations that supplied its operands."""
from dataclasses import dataclass, field
from itertools import islice, product
import re

import call_premises as cp
import premise_join as join

a, pre = cp.a, cp.pre
arg, txt = cp.arg, cp.txt
unwrap = join.j.p.unwrap


def form_key(text):
    return re.sub(r"\s+", "", text)


def result_name(decl):
    ret = arg(decl.node, "return_type")
    if ret is not None and ret.type == "named_return_type":
        return next((txt(c) for c in ret.named_children if c.type == "identifier"), "")
    return ""


def producer(search, node, scope):
    name, values = pre.call_parts(node)
    fn = arg(node, "function")
    method = fn is not None and fn.type == "field_expression"
    decls = [d for d in search.cat.byname.get(name, ()) if not d.library and d is not search.target
             and d.mode in {"proof", "exec"} and ("self" in d.params) == method
             and len(d.params) == len(values) and result_name(d)]
    if len(decls) > 1 and method:
        ty = pre.binding_closure.TermTypes(search.cat, search.target).infer(txt(values[0]), scope)
        owner = ty.lstrip("&").removeprefix("mut ").split("<")[0].split("::")[-1].strip()
        decls = [d for d in decls if d.owner.split("<")[0].split("::")[-1] == owner]
    if not method and fn is not None and txt(fn).startswith("crate::"):
        decls = [d for d in decls if txt(fn) == "crate::" + d.key]
    if len(decls) != 1:
        return None
    return decls[0]


def project_accessor(search, raw, scope):
    """Rewrite one accessor with its declared visible when_used_as_spec definition."""
    root = join.j.fs.node(raw)
    if root is None:
        return
    for node in a.walk(root):
        if node.type != "call_expression" or (decl := producer(search, node, scope)) is None:
            continue
        wrapper = decl.node.parent
        if wrapper is None or wrapper.type != "declaration_with_attrs":
            continue
        attrs = wrapper.text[:decl.node.start_byte-wrapper.start_byte]
        match = re.search(rb"when_used_as_spec\(\s*(\w+)\s*\)", attrs)
        if not match:
            continue
        specs = [d for d in search.cat.byname.get(match[1].decode(), ()) if d.mode == "spec"
                 and (d.module, d.owner) == (decl.module, decl.owner) and len(d.params) == len(decl.params)]
        if len(specs) != 1:
            continue
        spec, = specs
        body = arg(spec.node, "body")
        if body is None or (spec.module != search.target.module and b"open" not in spec.node.text[:body.start_byte-spec.node.start_byte].split()):
            continue
        items = [n for n in body.named_children if n.type not in a.SKIP]
        if len(items) != 1 or len(items[0].text) > 280 or items[0].type == "macro_invocation":
            continue
        expr = items[0]
        if expr.type == "reference_expression" and node.parent.type == "field_expression" and arg(node.parent, "value") == node:
            expr = arg(expr, "value")
        try:
            value = pre.substitute(expr, dict(zip(spec.params, map(txt, pre.call_parts(node)[1]))))
        except ValueError:
            continue
        lo, hi = node.start_byte-root.start_byte, node.end_byte-root.start_byte
        yield (root.text[:lo]+b"("+value.encode()+b")"+root.text[hi:]).decode()


def visible_definitions(search, use):
    """Collect dominating definitions; shadowing, writes and calls that use a local kill its old value."""
    definitions = {}
    for ancestor in reversed(list(cp.deps.enclosing(use))):
        block = ancestor.parent
        if block is None or block.type != "block":
            if ancestor.type in pre.loops.LOOPS and ancestor != use:
                definitions.clear()
            continue
        for child in block.named_children:
            if child.end_byte > ancestor.start_byte:
                break
            stmt = pre.unwrap_stmt(child)
            # A conservative may-write barrier for previously recorded origins.
            for n in a.walk(stmt) if definitions else ():
                if n.type in ("assignment_expression", "compound_assignment_expr"):
                    killed = a.logic.words(txt(arg(n, "left")))
                elif n.type == "call_expression":
                    # Shared borrows and ordinary immutable methods preserve prior bindings.
                    name, values = pre.call_parts(n)
                    decls = [d for d in search.cat.byname.get(name, ()) if not d.library and len(d.params)==len(values)]
                    if decls and all(all(b"&mut" not in param.text.replace(b" ", b"")
                                         and (param.type!="self_parameter" or b"&" in param.text)
                                         for param in arg(d.node,"parameters").named_children) for d in decls):
                        continue
                    killed = a.logic.words(txt(n))
                elif n.type == "reference_expression" and re.match(r"&\s*mut\b", txt(n)):
                    killed = a.logic.words(txt(n))
                else:
                    continue
                for name, (_, deps) in list(definitions.items()):
                    if killed & deps:
                        del definitions[name]
            if stmt.type == "let_declaration":
                pat, value = arg(stmt, "pattern"), arg(stmt, "value")
                if pat is None:
                    continue
                names = a.logic.words(txt(pat))
                for name, (_, deps) in list(definitions.items()):
                    if names & deps:
                        del definitions[name]
                if value is not None and pre.IDENT.fullmatch(txt(pat)):
                    name = txt(pat)
                    definitions[name] = (value, names | a.logic.words(txt(value)))
        if ancestor.type in pre.loops.LOOPS and ancestor != use:
            # The next iteration may enter after any write in the loop.
            definitions.clear()
    return {name: value for name, (value, _) in definitions.items()}


@dataclass
class Evidence:
    facts: list = field(default_factory=list)
    goals: list = field(default_factory=list)
    origins: int = 0
    paths: list = field(default_factory=list)

    def add(self, items, text, limit):
        if 0 < len(text) <= 480 and text not in items and len(items) < limit:
            items.append(text)


def evidence(search, need):
    """A bounded backward slice, with producer postconditions instantiated at the use site."""
    result = Evidence()
    definitions = visible_definitions(search, need.call)
    scope = pre.scope_at(search, need.statement)
    pending = [name for name in definitions if name in a.logic.words(need.actual)]
    substitutions = {}
    seen = set()
    for name in pending:
        if len(seen) == 6 or name in seen:
            continue
        seen.add(name)
        value = unwrap(definitions[name])
        if value.type == "call_expression":
            decl = producer(search, value, scope)
            if not decl:
                continue
            ret = result_name(decl)
            for post in join.atoms(a.j.clauses(decl, "ensures")):
                if ret not in a.logic.words(txt(post)) or re.search(r"\bold\s*\(", txt(post)):
                    continue
                try:
                    # Replace the result and all formals simultaneously to avoid capture.
                    _, actuals = pre.call_parts(value)
                    env = {ret: name}
                    for formal, actual in zip(decl.params, actuals):
                        if not pre.IDENT.fullmatch(formal):
                            raise ValueError("structured parameter")
                        env[formal] = pre.spec_value(actual, search, scope, {})
                    fact = pre.substitute(post, env)
                except ValueError:
                    continue
                result.add(result.facts, fact, 16)
                if txt(arg(post, "operator")) in ("==", "==="):
                    left, right = arg(post, "left"), arg(post, "right")
                    for side, other in ((left, right), (right, left)):
                        if txt(side) == ret and ret not in a.logic.words(txt(other)):
                            try:
                                replacement = pre.substitute(other, env)
                            except ValueError:
                                continue
                            if len(replacement) <= 240:
                                substitutions.setdefault(name, replacement)
            result.origins += 1
        elif value.type in ("identifier", "field_expression", "integer_literal", "index_expression",
                             "type_cast_expression", "binary_expression", "view_expression"):
            substitutions[name] = txt(value)
        pending.extend(sorted((a.logic.words(substitutions.get(name, "")) & definitions.keys()) - seen))
    current = need.actual
    for _ in range(2):
        active = {k:v for k,v in substitutions.items() if k in a.logic.words(current)}
        if not active:
            break
        try:
            current = pre.substitute(current, active)
        except ValueError:
            break
        if len(current) > 480 or form_key(current) == form_key(need.actual):
            break
        result.add(result.goals, current, 3)
    for raw in [need.actual, *result.goals]:
        for goal in project_accessor(search, raw, scope):
            result.add(result.goals, goal, 3)
    for raw in [need.actual, *result.goals]:
        node = join.j.fs.node(raw)
        if node is not None and node.type == "is_expression" and len(node.named_children) == 2:
            value, variant = node.named_children
            result.add(result.goals, "("+txt(value)+").is_"+txt(variant)+"()", 6)
    result.paths = transition_path(search, need.actual, result.facts)
    if result.paths:
        known_types = pre.binding_closure.TermTypes(search.cat, search.target)
        operands = {txt(v) for v in pre.call_parts(need.call)[1]}
        for step in result.paths:
            for slot, ty in list(step["slots"].items()):
                if slot in operands and known_types.infer(slot, scope) == ty:
                    step["bind"][slot] = slot
                    del step["slots"][slot]
            source = definitions.get(next(iter(step["bind"].values())))
            if "self" in step["slots"] and source is not None and source.type == "call_expression":
                origin = producer(search, source, scope)
                if origin and "self" in origin.params and origin.key.rsplit("::",1)[0] == step["owner_key"]:
                    step["bind"]["self"] = txt(pre.call_parts(source)[1][0])
                    del step["slots"]["self"]
    return result


def useful_facts(ev, goal):
    """Prefer facts that constrain the same operation on the produced value."""
    words = a.logic.words(goal)
    return sorted(ev.facts, key=lambda f: (-len(words & a.logic.words(f)), len(f)))[:3]


def observation(node):
    """Recognise an enum discriminant observed through a receiver's zero-argument method."""
    node = unwrap(node)
    if node is None or node.type != "is_expression" or len(node.named_children) != 2:
        return None
    accessor, variant = node.named_children
    accessor = unwrap(accessor)
    name, operands = pre.call_parts(accessor)
    fn = arg(accessor, "function")
    if fn is None or fn.type != "field_expression" or len(operands) != 1:
        return None
    place = unwrap(operands[0])
    if place.type == "unary_expression" and place.text.startswith(b"*"):
        place = unwrap(place.named_children[-1])
    old_name, old_args = pre.call_parts(place)
    if old_name == "old" and len(old_args) == 1:
        place = unwrap(old_args[0])
    return txt(place), name, txt(variant)


def observations(search, decl, post):
    """Expose a state hidden one level inside a transparent relational postcondition."""
    direct = observation(post)
    if direct:
        yield direct
        return
    if post.type != "call_expression":
        return
    name, args = pre.call_parts(post)
    method = arg(post, "function").type == "field_expression"
    specs = [d for d in search.cat.byname.get(name, ()) if not d.library and d.mode == "spec"
             and len(d.params) == len(args) and ("self" in d.params) == method]
    if len(specs) != 1:
        return
    spec, = specs
    body = arg(spec.node, "body")
    if body is None or (spec.module != decl.module and b"open" not in spec.node.text[:body.start_byte-spec.node.start_byte].split()):
        return
    env = dict(zip(spec.params, map(txt, args)))
    for atom in join.atoms(c for c in body.named_children if c.type not in a.SKIP):
        if observation(atom):
            try:
                obs = observation(join.j.fs.node(pre.substitute(atom, env)))
            except ValueError:
                continue
            if obs:
                yield obs


def transition_path(search, goal, facts):
    """Find a shortest path of length at most two between observed variants on one value."""
    target = observation(join.j.fs.node(goal))
    if target is None:
        return []
    place, op, dest = target
    starts = {obs[2] for f in facts if (obs := observation(join.j.fs.node(f))) and obs[:2] == target[:2]}
    if not starts or dest in starts:
        return []
    edges = []
    for decl in search.cat.rules:
        if decl.library or decl is search.target or not (owner := search.cat.call_owner(decl, search.target)):
            continue
        inputs = [o for n in join.atoms(a.j.clauses(decl, "requires"))
                  if (o := observation(n)) and o[1] == op and o[0] in decl.params]
        if not inputs:
            continue
        for n in join.atoms(a.j.clauses(decl, "ensures")):
            for out in observations(search, decl, n):
                for subject, _, src in inputs:
                    if out[:2] == (subject, op) and out[2] != src:
                        edges.append((src, out[2], owner, subject, decl))
    frontier = [(v, []) for v in sorted(starts)]
    for _ in range(2):
        following = []
        for state, path in frontier:
            for before, after, owner, subject, decl in edges:
                if before != state or after in starts or any(e["to"] == after for e in path):
                    continue
                params = decl.params
                step = dict(call=owner, bind={subject: place}, slots={k:t for k,t in params.items() if k != subject},
                            parameters=dict(params), owner_key=decl.key.rsplit("::",1)[0], to=after,
                            requires=[txt(n) for n in a.j.clauses(decl,"requires") if len(n.text) <= 190])
                if after == dest:
                    return [*path, step]
                following.append((after, [*path, step]))
        frontier = following[:32]
    return []


def assemble(path, arguments):
    if not isinstance(arguments, list) or len(arguments) != len(path):
        return ""
    calls = []
    for step, given in zip(path, arguments):
        if not isinstance(given, dict) or given.keys() != step["slots"].keys():
            return ""
        if any(not isinstance(v, str) or len(v) > 320 or not a.logic.expression(v) for v in given.values()):
            return ""
        env = {**given, **step["bind"]}
        for k, ty in step["parameters"].items():
            if k != "self" and ty.startswith("&mut ") and not env[k].startswith("&mut "):
                env[k] = "&mut (" + env[k] + ")"
        method = step["call"].split("::")[-1] if "self" in env else step["call"]
        calls.append(join.j.ct.induction.branch.call_text(method, step["parameters"], env))
    return "\n".join(calls)


def candidates(search, need, evidence, facts):
    """Join projected goals and producer facts with existing repository proof declarations."""
    from call_premise_rules import options
    from dataclasses import replace
    found = {}
    for goal in [need.actual, *evidence.goals]:
        for option in options(search, replace(need, actual=goal), facts, producer_facts=evidence.facts):
            if option.call:
                found.setdefault(option.call, option)
    if not found:
        # A wrapper's open body supplies correlated arguments to a repository premise.
        # These templates suggest calls, never facts asserted on the model's behalf.
        short = options(search, need, facts)
        heads = {(pre.call_parts(node)[0], len(pre.call_parts(node)[1]))
                 for row in short for f in row.premises if (node := join.j.fs.node(f)) is not None
                 and node.type == "call_expression"}
        if heads:
            templates = inverse_templates(search, need, heads)
            if templates:
                for goal in [*evidence.goals, need.actual]:
                    for row in options(search, replace(need, actual=goal), facts, producer_facts=templates):
                        if row.call:
                            found.setdefault(row.call, row)
    if not found and short:
        from call_premise_rules import Option, receiver_match
        signatures = {o.signature:o for o in short}
        domain = operand_domain(search, need)
        for decl in search.cat.rules:
            if decl.library or decl is search.target:
                continue
            owner = search.cat.call_owner(decl, search.target)
            signature = (owner or "")+"("+", ".join(k+": "+v for k,v in decl.params.items())+")"
            if signature not in signatures:
                continue
            for rule in join.rules(decl):
                for raw in [need.actual, *evidence.goals]:
                    goal = join.j.fs.node(raw)
                    if goal is None:
                        continue
                    seed = join.unify(rule.post, goal, rule.variables, {})
                    if seed is None:
                        seed = receiver_match(rule.post, goal, rule.variables)
                    if seed is None:
                        continue
                    missing = [k for k in decl.params if k not in seed]
                    if not 1 <= len(missing) <= 2:
                        continue
                    choices = [domain.get(clean_type(decl.owner if k=="self" else decl.params[k]), [])[:3] for k in missing]
                    for values in islice(product(*choices), 3):
                        call = join.call(search.cat, search.target, rule, {**seed, **dict(zip(missing,values))})
                        found.setdefault(call, Option(signature, txt(rule.post), tuple(map(txt,rule.pre)), call))
                    if len(found)>=3:
                        return list(found.values())[:3]
    return list(found.values())[:3]


def clean_type(ty):
    return re.sub(r"^&\s*(mut\s+)?", "", ty).strip()


def operand_domain(search, need):
    """Terms at the current call, one typed field projection, then other in-scope locals."""
    types = pre.binding_closure.TermTypes(search.cat, search.target)
    scope = pre.scope_at(search, need.statement)
    scope["self"] = search.target.owner if "self" in search.target.params else ""
    domain = {}
    goal = join.j.fs.node(need.actual)
    for node in [*join.j.subterms(need.call), *(join.j.subterms(goal) if goal is not None else ())]:
        term = txt(node)
        if len(term) > 170:
            continue
        ty = clean_type(types.infer(term, scope))
        if ty:
            domain.setdefault(ty, []).append(term)
            for name, field_ty in types.members(ty):
                domain.setdefault(clean_type(field_ty), []).append("("+term+")."+name)
    for name, ty in scope.items():
        if ty:
            domain.setdefault(clean_type(ty), []).append(name)
    return {k:list(dict.fromkeys(v)) for k,v in domain.items()}


def inverse_templates(search, need, heads):
    """Instantiate only open predicates whose body contains a requested premise head."""
    domain = operand_domain(search, need)
    result = []
    for decl in search.cat.decls:
        if decl.library or decl.mode != "spec" or clean_type(decl.result) != "bool" or len(decl.params) > 3:
            continue
        body = arg(decl.node, "body")
        if body is None or len(body.text) > 2200 or (decl.module != search.target.module and
                b"open" not in decl.node.text[:body.start_byte-decl.node.start_byte].split()):
            continue
        projections = []
        for atom in join.atoms(c for c in body.named_children if c.type not in a.SKIP):
            if atom.type == "call_expression":
                name, args = pre.call_parts(atom)
                if (name, len(args)) in heads:
                    projections.append(atom)
        if not projections:
            continue
        choices = [domain.get(clean_type(decl.owner if k=="self" else ty), [])[:4]
                   for k,ty in decl.params.items()]
        for values in islice(product(*choices), 12):
            env = dict(zip(decl.params, values))
            for atom in projections:
                try:
                    term = pre.substitute(atom, env)
                except ValueError:
                    continue
                if len(term) < 480 and term not in result:
                    result.append(term)
                if len(result) == 48:
                    return result
    return result
