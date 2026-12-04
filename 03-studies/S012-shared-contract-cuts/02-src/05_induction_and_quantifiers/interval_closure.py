"""Compile adjacent order contracts into an interval induction over paired observations."""
import re
from dataclasses import dataclass

from premise_join import partial, j


def text(node):
    return j.fs.text(node)


def names(expr):
    return set(re.findall(r"\b([A-Za-z_]\w*)\s*\(", expr))


def substitute(expr, mapping):
    return re.sub(r"\b[A-Za-z_]\w*\b", lambda m: mapping.get(m[0], m[0]), expr)


def contracts(cat, target, roots):
    """Read at most two visible specification layers from each entry requirement."""
    seen = set()
    frontier = list(roots)
    result = list(roots)
    for _ in range(2):
        next_layer = []
        for expr in frontier:
            for name in names(expr):
                ds = [d for d in cat.byname.get(name, ()) if d.mode == "spec" and not d.library]
                local = [d for d in ds if d.owner == target.owner and d.module == target.module]
                choices = local or ds
                if len(choices) != 1 or choices[0] in seen:
                    continue
                decl = choices[0]
                seen.add(decl)
                body = decl.node.child_by_field_name("body")
                if body is not None and len(body.text) <= 4800:
                    next_layer.append(text(body))
        result.extend(next_layer)
        frontier = next_layer
    return result


def operands(node):
    if node.type == "binary_expression":
        return [text(node.child_by_field_name(key)) for key in ("left", "right")]
    if node.type == "call_expression":
        return [text(x) for x in node.child_by_field_name("arguments").named_children]
    return []


def pair(cat, d, scope):
    node = j.parse_formula(scope.goal)
    raw = operands(node)
    if len(raw) != 2:
        return
    if all(x in dict(scope.bind) for x in raw) and node.type == "call_expression":
        body = node.child_by_field_name("function")
        decls = [x for x in cat.byname.get(text(body).split(".")[-1], ()) if
                 x.owner == d.owner and x.module == d.module and x.mode == "spec"]
        if len(decls) == 1:
            decl = decls[0]
            children = decl.node.child_by_field_name("body").named_children
            if len(children) == 1:
                mapped = dict(zip([k for k in decl.params if k != "self"], raw))
                raw = [substitute(arg, mapped) for arg in operands(children[0])]
    if len(raw) != 2:
        return
    guard = " && ".join(scope.guards)
    for binder, ty in scope.bind:
        for expr in raw:
            if not re.search(r"\b"+re.escape(binder)+r"\b", expr) or expr == binder:
                continue
            pattern = re.escape(expr).replace(re.escape(binder), "(.+?)", 1)
            other = raw[1-raw.index(expr)]
            m = re.fullmatch(pattern, other)
            if not m:
                continue
            endpoint = m[1]
            for low, high in ((binder, endpoint), (endpoint, binder)):
                order = re.search(r"(?<![\w.])"+re.escape(low)+r"\s*(<=?)\s*"+re.escape(high)+r"(?![\w.])", guard)
                if order:
                    return low, high, substitute(expr, {binder: "interval_index"})


def ordered_rules(cat, target, entry, goal):
    """Join edge premises from entry specs to order-producing repository contracts."""
    heads = set.union(set(), *(names(x) for x in entry))
    goal_heads = set.union(set(), *(names(x) for x in contracts(cat, target, [goal])))
    edges, base = [], []
    edge_facts = set()
    for d in cat.decls:
        if d == target or d.mode != "proof" or d.library or d.result or len(d.params) not in (1, 2):
            continue
        path = cat.call_owner(d, target)
        if not path or "self" in d.params:
            continue
        args = list(d.params)
        pres = " ".join(text(x) for x in j.clauses(d, "requires"))
        posts = [re.sub(r"#\[trigger\]\s*", "", text(x)) for x in j.clauses(d, "ensures")]
        if len(args) == 2:
            shared = re.findall(r"\b(\w+)\(\s*"+args[0]+r"\s*,\s*"+args[1]+r"\s*\)", pres)
            if not heads.intersection(shared):
                continue
            for post in posts:
                if re.search(r"\s<={0,1}\s", post) and set(args) <= set(re.findall(r"\w+", post)):
                    if not names(post) or names(post) & goal_heads:
                        edges.append((path, tuple(args), post.replace("Self::", path.rsplit("::", 1)[0]+"::")))
                        edge_facts.update(names(pres))
                        break
        elif any(names(post) & goal_heads and "<" in post for post in posts):
            base.append((path, names(pres)))
    boundary = {path for path, facts in base if facts & (heads | edge_facts)}
    return sorted(set(edges))[:4], sorted(boundary)[:3]


@dataclass
class Plan:
    body: str
    steps: list
    essential: str


def plans(cat, d):
    posts = j.clauses(d, "ensures")
    if len(posts) != 1 or posts[0].type != "quantifier_expression":
        return
    post = posts[0]
    formula = post.child_by_field_name("body")
    if formula is None or formula.type != "binary_expression":
        return
    left = formula.child_by_field_name("left")
    right = formula.child_by_field_name("right")
    if post.text[left.end_byte-post.start_byte:right.start_byte-post.start_byte].strip() != b"==>":
        return
    header = post.text[:left.end_byte-post.start_byte].decode().strip()
    frame = "assert "+header+" implies "+right.text.decode().strip()+" by {\n};"
    requires = [text(n) for n in j.clauses(d, "requires")]
    for scope, _, _ in partial.scopes(d):
        if not scope.guards or not 1 <= len(scope.bind) <= 2:
            continue
        endpoints = pair(cat, d, scope)
        if not endpoints:
            continue
        low, high, obs = endpoints
        edges, bases = ordered_rules(cat, d, contracts(cat, d, requires), scope.goal)
        if not edges:
            continue
        def observe(index):
            return substitute(obs, {"interval_index": index})

        for reverse in (False, True):
            def ordered(a, b):
                return (b, a) if reverse else (a, b)

            def connect(a, b):
                x, y = ordered(observe(a), observe(b))
                return [f"{path}({x}, {y});" for path, _, _ in edges]

            # Lift each transitive edge inequality to an invariant from the first
            # observation to a moving index. At distance zero strict order is vacuous.
            x, y = ordered(observe(low), observe("("+low+" + delta)"))
            claims = [substitute(post, dict(zip(args, (x, y)))) for _, args, post in edges]
            distance = high+" - "+low
            step = connect("("+low+" + first_bad - 1)", "("+low+" + first_bad)")
            body = [
                "let distance: int = "+distance+";",
                "let chain = Seq::<bool>::new((distance + 1) as nat, |delta: int|",
                "    delta == 0 || ("+" && ".join(claims)+"));",
                "if !chain[distance] {",
                "assert(chain.contains(false));",
                "chain.index_of_first_ensures(false);",
                "let first_bad = chain.index_of_first(false).unwrap();",
                "assert(first_bad > 0);",
                "assert(chain[first_bad - 1]);",
                *step, "assert(chain[first_bad]);", "}",
            ]
            body.extend(f"{name}({observe(k)});" for name in bases for k in (low, high))
            inner = "\n".join(body)
            yield Plan("{\n"+frame.replace("by {\n}", "by {\n"+inner+"\n}")+"\n}",body,step[0])
        return
