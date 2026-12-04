"""Factor a relation across transition arms, then eliminate a shared existential witness."""
from collections import defaultdict
from dataclasses import dataclass, replace
from itertools import combinations, product
import json
import re

import binding_families as binding

j, p = binding.j, binding.j.p
sl = binding.backward.slicing
fs = j.fs


def plain(node):
    node = p.unwrap(node)
    if node.type == "attribute_expression":
        return plain(node.named_children[-1])
    return node


def qualify_pattern(pattern, typ):
    # Restore the namespace at the call site when the defining match uses a short enum name.
    base = typ.rsplit("::", 1)[-1]
    return re.sub(r"(?<![\w:])" + re.escape(base) + r"::", typ + "::", pattern)


def arm_facts(search, arm):
    hit = sl.decl_for(search.cat, arm.owner, arm.expr)
    if not hit:
        return [], []
    spec, args = hit
    body = sl.project.spec.simple(spec)
    if body is None:
        return [], []
    env = dict(zip(spec.params, (fs.replace(a, arm.env) for a in args)))
    facts, guards = [], []
    def clauses(expr, bound=frozenset()):
        for n in sl.project.guard.conjuncts(expr):
            if n.type == "block":
                children = [x for x in n.named_children if x.type not in j.sr.COMMENTS]
                children = [x.named_children[0] if x.type == "declaration_with_attrs" and len(x.named_children) == 1
                            else x for x in children]
                if not children or any(x.type != "let_declaration" for x in children[:-1]):
                    continue
                pats = [p.arg(x, "pattern") for x in children[:-1]]
                if any(q is None or q.type != "identifier" for q in pats):
                    continue
                yield from clauses(children[-1], bound.union(fs.text(q) for q in pats))
            elif not bound.intersection(binding.proof.local.words(fs.text(n))):
                yield n
    for n in clauses(body):
        try:
            value = fs.replace(n, env)
        except ValueError:
            continue
        facts.append(value)
        if n.type == "matches_expression":
            lhs, pat = n.named_children[0], n.named_children[-1]
            guards.append((fs.replace(lhs, env), fs.text(pat)))
    return facts, guards


def nested_step(search, owner, post, binding_map):
    """Expose a positive exists whose body calls a match-defined public relation."""
    hit = sl.decl_for(search.cat, owner, post)
    if not hit:
        return
    pred, args = hit
    expr = sl.project.spec.simple(pred)
    if expr is None or expr.type != "quantifier_expression" or not fs.text(expr).startswith("exists"):
        return
    params, call = expr.named_children[0], expr.named_children[-1]
    if len(params.named_children) != 1 or call.type != "call_expression":
        return
    name = fs.text(params.named_children[0]).split(":")[0].strip()
    if not name.isidentifier():
        return
    # Resolve a short call in its defining module, then render the callable path at the target.
    fn, actual = p.call(call)
    called = fn.split("::")[-1]
    decls = [d for d in search.cat.byname.get(called, ())
             if d.module == pred.module and d.mode == "spec" and len(d.params) == len(actual)]
    if len(decls) != 1:
        return
    decl = decls[0]
    path = search.cat.call_owner(decl, search.target)
    root = sl.project.spec.simple(decl)
    if not path or root is None or root.type != "match_expression":
        return
    selector = fs.text(p.arg(root, "value"))
    env = dict(zip(pred.params, (fs.replace(a, binding_map) for a in args)))
    if name in env or selector not in decl.params or fs.text(actual[list(decl.params).index(selector)]) != name:
        return
    typ = decl.params[selector]
    if "::" not in typ and decl.module:
        typ = "crate::" + "::".join((*decl.module, typ))
    branches = p.arg(root, "body").named_children
    patterns = [qualify_pattern(fs.text(p.arg(a, "pattern")), typ) for a in branches if a.type == "match_arm"]
    if not 2 <= len(patterns) <= 32 or any(" if " in pat for pat in patterns):
        return
    var = "contract_step"
    env[name] = var
    formula = path + "(" + ", ".join(fs.replace(a, env) for a in actual) + ")"
    return ("let " + var + " = choose|" + var + ": " + typ + "| " + formula + ";\nmatch " +
            var + " {\n" + "\n".join(v + " => {}," for v in patterns) + "\n}")


@dataclass
class Producer:
    path: str
    call: str
    posts: list
    eliminate: str


@dataclass
class Group:
    relation: str
    frame: str
    typ: str
    evidence: str
    producers: list
    branches: int
    active: int
    frame_arms: int
    goals: list

    def prompt(self):
        lines = ["A transition either preserves the state (" + self.frame + ") or satisfies " +
                 self.relation + " for one event contract_event.",
                 "The program binds all parameters and enumerates combinations. Select one required action ID. " +
                 "Prefer a conclusion that exposes the state observations in the goals. " +
                 "An 'open' action also splits the existential step in that conclusion.",
                 "Return only a JSON object with key require and one action ID.", "Goals:"]
        lines.extend(self.goals[:7])
        for i, prod in enumerate(self.producers):
            lines.append("P" + str(i) + " use " + ", ".join(prod.posts))
            if prod.eliminate:
                lines.append("E" + str(i) + " open " + prod.posts[-1])
        return "\n".join(lines)

    def candidates(self, required=None, conclusion=""):
        # 0 = omit, 1 = use conclusions, 2 = use and eliminate their existential.
        domains = [range(3 if x.eliminate else 2) for x in self.producers]
        for states in sorted(product(*domains), key=lambda v: (sum(v), v)):
            if not any(states):
                continue
            actions = ["P"+str(i) for i, n in enumerate(states) if n] + ["E"+str(i) for i,n in enumerate(states) if n==2]
            if required is not None and required not in actions:
                continue
            steps = ["let contract_event = choose|contract_event: " + self.typ + "| " + self.relation + ";"]
            steps.extend(p.call for p, n in zip(self.producers, states) if n)
            for producer, n in zip(self.producers, states):
                if n == 2:
                    steps.append(producer.eliminate.replace(" => {},", " => {"+conclusion+"},"))
            steps.append(conclusion)
            yield actions, self.evidence + "\nif !(" + self.frame + ") {\n" + "\n".join(steps) + "\n} else {" + conclusion + "}"

    def selection(self, reply):
        try:
            value = json.loads(re.sub(r"^\s*```(?:json)?\s*|\s*```\s*$", "", reply.strip()))["require"]
        except (ValueError, KeyError, TypeError):
            return None
        return value if any(value in acts for acts, _ in self.candidates()) else None


def discover(search, goals):
    trans = sl.transition(search)
    if not trans or "contract_event" in search.target.params or "contract_step" in search.target.params:
        return []
    arms = [arm_facts(search, arm) for arm in trans.arms]
    rules = defaultdict(list)
    for decl in search.cat.rules:
        path = search.cat.call_owner(decl, search.target)
        if decl.library or decl is search.target or not path or not 2 <= len(decl.params) <= 7 or decl.result:
            continue
        for pre in j.clauses(decl, "requires"):
            n = plain(pre)
            if n.type != "call_expression":
                continue
            args = p.call(n)[1]
            cols = tuple(fs.text(a) for a in args)
            if len(cols) == len(decl.params) and set(cols) == set(decl.params):
                rules[p.call(n)[0]].append((decl, path, cols))
    groups = []
    for head, declarations in rules.items():
        hits = {}
        for i, (facts, guards) in enumerate(arms):
            rows = []
            for fact in facts:
                n = j.parse_formula(fact)
                if n is not None and n.type == "call_expression" and p.call(n)[0] == head:
                    rows.append(tuple(fs.text(a) for a in p.call(n)[1]))
            if len(rows) == 1:
                hits[i] = rows[0]
        if len(hits) < 2 or len({len(v) for v in hits.values()}) != 1:
            continue
        columns = list(zip(*hits.values()))
        changed = [i for i, vals in enumerate(columns) if len(set(vals)) > 1]
        if len(changed) != 1:
            continue
        varying = changed[0]
        common = [vals[0] if i != varying else "contract_event" for i, vals in enumerate(columns)]
        missing = [i for i in range(len(arms)) if i not in hits]
        # A frame equality must occur positively on every other arm.
        equalities = []
        for a, b in combinations((v for i,v in enumerate(common) if i != varying), 2):
            forms = {binding.backward.key(l + op + r) for l,r in ((a,b),(b,a)) for op in (" == ", " === ")}
            if missing and all(any(binding.backward.key(f) in forms for f in arms[k][0]) for k in missing):
                equalities.append(a + " == " + b)
        if len(equalities) != 1:
            continue
        frame = equalities[0]
        terms = [v for i,v in enumerate(common) if i != varying and "." in v]
        mentioned = [goal for goal in goals if any(v in goal for v in terms)]
        if len(mentioned) < 2:
            continue
        rel = head + "(" + ", ".join(common) + ")"
        typ = declarations[0][0].params[declarations[0][2][varying]]
        if any(len(cols)!=len(columns) or d.params[cols[varying]] != typ for d,_,cols in declarations):
            continue
        producers = []
        for d, path, cols in declarations:
            mapping = dict(zip(cols, common))
            posts = j.clauses(d, "ensures")
            descriptions = [fs.replace(n, mapping) for n in posts]
            nested = next((action for n in posts if (action := nested_step(search, d, n, mapping))), "")
            producers.append(Producer(path, path+"("+", ".join(mapping[k] for k in d.params)+");", descriptions, nested))
        if not 1 <= len(producers) <= 4:
            continue
        steps = {}
        for i, args in hits.items():
            body = binding.proof.claim(head + "(" + ", ".join(args) + ")")
            for value, pat in reversed(arms[i][1]):
                if set(re.findall(r"\b[a-z_]\w*\b", pat)) & set(re.findall(r"\b[a-z_]\w*\b", args[varying])):
                    body = "if let " + pat + " = " + value + " {\n" + body + "\n}"
            steps[i] = body
        enum = search.target.params[trans.selector]
        cases = sl.Transition(trans.selector, [sl.Arm(qualify_pattern(a.pattern, enum), a.expr, a.env, a.owner) for a in trans.arms])
        disjunction = "(" + frame + ") || (exists|contract_event: " + typ + "| " + rel + ")"
        evidence = binding.proof.claim(disjunction, cases.assemble(steps))
        groups.append(Group(rel, frame, typ, evidence, producers, len(arms), len(hits), len(missing), goals))
    return groups


def guarded_group(search, group):
    """Retain observable equalities on every arm yielding the same variant of the witness."""
    relation = j.parse_formula(group.relation)
    head, columns = p.call(relation)
    event = [fs.text(q) for q in columns].index("contract_event")
    goal_terms = {j.form(q) for goal in group.goals for q in j.subterms(j.parse_formula(goal))}
    by_variant = defaultdict(list)
    for arm in sl.transition(search).arms:
        facts, _ = arm_facts(search, arm)
        rows = [p.call(n)[1] for f in facts if (n := j.parse_formula(f)) is not None and p.call(n)[0] == head]
        if not rows:
            continue
        variant_expr = fs.text(rows[0][event])
        variant = re.fullmatch(r"(?:\w+::)+(\w+)(?:\(.*\)|\s*\{.*\})?", variant_expr)
        if not variant or len(rows) != 1:
            return None
        observed = set()
        for raw in facts:
            n = j.parse_formula(raw)
            if n is None:
                continue
            eq = p.binary(n, "==") or p.binary(n, "===")
            if not eq or not any(j.form(q) in goal_terms for q in eq):
                continue
            # Transport a named observation between two in-scope states of the same declared type.
            sides = [re.fullmatch(r"(\w+)((?:@?\.\w+)+)", fs.text(q)) for q in eq]
            if not all(sides):
                continue
            left, right = sides
            env = search.target.params
            if left[1] != right[1] and left[2] == right[2] and left[1] in env and env[left[1]] == env.get(right[1]):
                observed.add(raw)
        by_variant[variant[1]].append(observed)
    conditions = []
    for name, sets in sorted(by_variant.items()):
        for eq in sorted(set.intersection(*sets)):
            conditions.append("((contract_event is " + name + ") ==> (" + eq + "))")
    if not conditions or len(conditions) > 4:
        return None
    predicate = "#[trigger] " + group.relation + " && " + " && ".join(conditions)
    binder = "exists|contract_event: " + group.typ + "| "
    evidence = group.evidence.replace(binder + group.relation, binder + predicate, 1)
    return replace(group, relation=predicate, evidence=evidence)
