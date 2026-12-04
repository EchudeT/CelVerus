"""Construct a typed evidence slice and compile a proposed intermediate proposition at its proof site."""
from collections import defaultdict, deque
from dataclasses import dataclass
import re

import obligation_factor as factor
import trigger_preserving_factor as exact

p, fs = factor.p, factor.fs


def compact(raw):
    return " ".join(raw.split())


def words(raw):
    return set(re.findall(r"[A-Za-z_]\w*", raw))


def binder_traits(cat, target):
    bounds = defaultdict(set)
    owner = target.node
    while owner is not None:
        if owner.type in ("function_item", "impl_item", "trait_item"):
            params = p.arg(owner, "type_parameters")
            if params is not None:
                for param in params.named_children:
                    name, bound = p.arg(param, "name"), p.arg(param, "bounds")
                    if name is not None and bound is not None:
                        bounds[fs.text(name)].update(words(fs.text(bound)))
            where = next((c for c in owner.named_children if c.type == "where_clause"), None)
            if where is not None:
                for pred in where.named_children:
                    left, sep, right = pred.text.decode().partition(":")
                    if sep and re.fullmatch(r"\w+", left.strip()):
                        bounds[left.strip()].update(words(right))
        owner = owner.parent
    return {k: cat.trait_closure(v) for k, v in bounds.items()}


def use_paths(raw):
    """Resolve named, grouped, renamed and wildcard vstd imports from Rust use trees."""
    imports = defaultdict(set)
    tree = p.rep.syntax().parse(raw).root_node
    def walk(node, prefix):
        if node.type == "scoped_use_list":
            path, entries = p.arg(node, "path"), p.arg(node, "list")
            if entries is not None:
                walk(entries, prefix + (fs.text(path) + "::" if path is not None else ""))
        elif node.type == "use_list":
            for child in node.named_children:
                walk(child, prefix)
        elif node.type == "use_as_clause":
            path, alias = p.arg(node, "path"), p.arg(node, "alias")
            if path is not None and alias is not None:
                imports[fs.text(alias)].add(prefix + fs.text(path))
        else:
            path = prefix + node.text.decode().replace(" ", "")
            imports[path.rsplit("::", 1)[-1]].add(path)
    for n in p.rep.walk(tree):
        if n.type == "use_declaration" and (arg := p.arg(n, "argument")) is not None:
            walk(arg, "")
    return imports


@dataclass(frozen=True)
class Entry:
    name: str
    path: str
    text: str
    rank: tuple


@dataclass
class Site:
    post: str
    owner: str
    givens: list
    scope: dict
    operations: list
    leaf: str
    entries: list

    def wrap(self, content):
        for op in reversed(self.operations):
            if op[0] == "if":
                content = "if " + op[1] + " {\n" + content + "\n}"
            else:
                bind = ", ".join(k + (": "+v if v else "") for k,v in op[1].items())
                content = "assert forall |" + bind + "| " + op[2] + " by {\n" + content + "\n}"
        return content


def source_entry(d, path):
    body = p.arg(d.node, "body")
    header = factor.header(d) if body is not None else compact(d.node.text.decode().rstrip(";"))
    holder = d.node.parent
    attrs = " ".join(c.text.decode() for c in holder.named_children if c.type == "attribute_item"
                     and b"opaque" in c.text) if holder.type == "declaration_with_attrs" else ""
    if d.mode == "spec" and body is not None and b"unimplemented!" not in body.text:
        header += " " + compact(re.sub(r"//[^\n]*", "", body.text.decode()))
    return compact(f"{path} | {attrs} {header}")


def evidence(cat, target, seeds, bounds):
    imports = use_paths(cat.modules[target.file])
    local = [d for d in cat.decls if not d.library and d is not target and d.mode in ("proof","spec")]
    by_name = defaultdict(list)
    library = []
    for d in cat.decls:
        if not d.library or not d.public or d.mode not in ("proof","spec"):
            continue
        full = "vstd::" + d.key
        if full in imports.get(d.name, ()) or full.rsplit("::",1)[0]+"::*" in imports.get("*",()):
            library.append((d,d.name))
        else:
            for alias in imports:
                if alias != d.name and full in imports[alias]:
                    library.append((d,alias))
                    break
        # A fully qualified reference is usable without a use declaration.
        if full in seeds:
            library.append((d,full))
    for d, name in library:
        by_name[name].append((d, name))
        by_name[d.name].append((d,name))
    named = {}
    for d in local:
        owners = [k+"::"+d.name for k, traits in bounds.items() if d.kind == "trait_item" and d.owner in traits]
        paths = owners or [cat.call_owner(d, target)]
        for path in paths:
            if not path and d.mode == "spec" and d.module == target.module and d.kind == "impl_item":
                path = d.owner + "::" + d.name
            if path:
                by_name[d.name].append((d, path))
                named[(d,path)] = bool(owners)
    root = words(seeds)
    if "@" in seeds:
        root.add("view")
    if "[" in seeds:
        root.add("index")
    levels = {}
    queue = deque((name,0) for name in sorted(root))
    visited = set()
    while queue:
        name, level = queue.popleft()
        if name in visited or level > 4:
            continue
        visited.add(name)
        for d,path in by_name.get(name,()):
            if d.mode != "spec":
                continue
            key = d,path
            if key in levels:
                continue
            levels[key] = level
            body = p.arg(d.node, "body")
            if body is not None and len(body.text) <= 4000:
                queue.extend((v,level+1) for v in sorted(words(body.text.decode()) & by_name.keys()))
    reached = root | {d.name for d,_ in levels}
    entries = []
    for (d,path),level in levels.items():
        txt = source_entry(d,path)
        entries.append(Entry(d.name,path,txt,(0 if level == 0 else level+1, -len(words(txt)&root),len(txt),path)))
    for (d,path), inherited in named.items():
        if d.mode != "proof":
            continue
        spec = source_entry(d,path)
        intersect = len(words(spec) & reached & by_name.keys())
        if inherited or intersect:
            entries.append(Entry(d.name,path,spec,(1 if inherited else 3, -intersect,len(spec),path)))
    type_names = words(" ".join([target.owner, *target.params.values()]))
    reached_words = root | set().union(*(words(e.text) for e in entries))
    tree = p.rep.syntax().parse(cat.modules[target.file]).root_node
    for node in p.rep.walk(tree):
        if node.type not in ("const_item","struct_item","enum_item","type_item"):
            continue
        name_node = p.arg(node,"name")
        if name_node is None:
            continue
        name = fs.text(name_node)
        if name not in reached_words and name not in type_names:
            continue
        txt = compact(re.sub(r"//[^\n]*","",node.text.decode()))
        entries.append(Entry(name,name,txt,(2 if name in root else 4,-int(name in type_names),len(txt),name)))
    return sorted(entries, key=lambda e:e.rank)


def sites(cat, target):
    cat = factor.j.visible_transport.Catalog(cat)
    bounds = binder_traits(cat, target)
    givens = [n.text.decode() for n in factor.j.clauses(target,"requires")]
    owner = factor.header(target).split(" requires")[0].split(" ensures")[0]
    if target.owner:
        owner = target.owner + " | " + owner
    if bounds:
        owner += " | type bounds " + ", ".join(k+": "+" + ".join(sorted(v)) for k,v in bounds.items())
    out = []
    for post in factor.j.clauses(target,"ensures"):
        raw = post.text.decode()
        focus = fs.Focus(cat,target)
        focus.used.update(words(" ".join([raw,*givens])))
        node = focus.shape(raw)
        ops,scope = [],dict(target.params)
        conditions = []
        while node["kind"] in ("forall","implies"):
            if node["kind"] == "forall":
                ops.append(("forall",node["bind"],node["body"]))
                scope.update(node["bind"])
            else:
                ops.append(("if",node["guard"]))
                conditions.append(node["guard"])
            node = node["child"]
        entries = evidence(cat,target," ".join([raw,node["expr"],*conditions,*givens]),bounds)
        out.append(Site(raw,owner,givens+conditions,scope,ops,node["expr"],entries))
    return out


def card(site):
    visible = []
    used = 0
    for e in site.entries:
        if used+len(e.text) <= 4700 and len(visible)<11:
            visible.append(e)
            used += len(e.text)
    remaining = [e for e in site.entries if e not in visible][:20]
    parts = ["Propose one intermediate Verus proposition for this proof site. You may invent a quantified relation, "
             "witness, case split, or induction invariant. Answer in separate fenced blocks labeled cut (Boolean), "
             "derive (ghost statements establishing cut), and use (statements from cut to goal; may be empty). "
             "Both blocks run in the local scope below. For recursive calls to the enclosing function supply "
             "a measure block with its decreases expression. Optional caller block containing 'yes' puts all blocks "
             "in the enclosing function scope instead, with the original postcondition as goal. To inspect a declaration "
             "first, return only a read block with its path(s).",
             "Enclosing signature: "+site.owner, "Original postcondition: "+site.post,
             "Local variables: "+", ".join(k+(": "+v if v else "") for k,v in site.scope.items()),
             *("Given "+compact(g) for g in site.givens), "Local goal: "+site.leaf]
    parts.extend(e.text for e in visible)
    if remaining:
        parts.append("Also available by name: "+", ".join(e.path for e in remaining))
    return "\n".join(parts), remaining


FENCE = chr(96)*3
SECTIONS = re.compile(r"(?ms)^[ \t]*"+FENCE+r"([A-Za-z]*)[ \t]*\r?\n(.*?)^[ \t]*"+FENCE+r"[ \t]*$")
TRUST = re.compile(r"\b(?:assume|admit|assume_specification|external_body|external|axiom|unsafe|unimplemented|todo|unreachable_unchecked)\b|verifier::(?:external|assume)")


def sections(answer):
    return {name.lower(): body.strip() for name,body in SECTIONS.findall(answer or "")}


def clean_stmts(block):
    if not block:
        return ""
    if TRUST.search(block):
        return None
    prefix = "verus! { proof fn check() "
    enclosed = ("{\n"+block+"\n}").encode()
    tree = p.rep.syntax().parse(prefix.encode()+enclosed+b" }").root_node
    outer = next((n for n in p.rep.walk(tree) if n.type == "function_item"),None)
    if outer is None or p.arg(outer,"body") is None or p.arg(outer,"body").text != enclosed:
        return None
    # Verus is authoritative on the supported proof syntax. Keep complete statements, incl. nested helpers.
    return block


def expression(raw):
    if not raw or TRUST.search(raw) or ";" in raw or fs.node(raw) is None:
        return None
    return raw


@dataclass(frozen=True)
class Plan:
    body: str
    measure: str
    without_cut: str
    cut: str
    mode: str


def plans(site, reply):
    seg = sections(reply)
    derive = clean_stmts(seg.get("derive",""))
    use = clean_stmts(seg.get("use",""))
    if derive is None or use is None:
        return []
    cut = expression(seg.get("cut","").rstrip(";"))
    metric = expression(seg.get("measure","").removeprefix("decreases ").rstrip(",;")) or ""
    caller = seg.get("caller","").lower() in ("yes","true","caller")
    wrap = (lambda v:v) if caller else site.wrap
    if cut is None:
        direct = clean_stmts(seg.get("rust",seg.get("verus","")))
        return [Plan(wrap(direct),metric,wrap(""),"","direct")] if direct else []
    outputs = []
    if head := exact.quantified_head(cut):
        outputs.append(head+"\n"+derive+"\n}\n"+use)
    outputs.extend(["assert("+cut+") by {\n"+derive+"\n}\n"+use,
                    derive+"\nassert("+cut+");\n"+use])
    return [Plan(wrap(body),metric,wrap(use),cut,"caller" if caller else "local")
            for body in dict.fromkeys(outputs)]


def patch(raw, target, body, measure):
    region = p.arg(target.node,"body")
    if not region:
        raise ValueError("missing target body")
    head = raw[:region.start_byte]
    if measure:
        previous = p.clause(target.node,"decreases")
        if previous:
            # Preserve the original termination condition when one exists.
            if factor.normal(fs.text(previous[0])) != factor.normal(measure):
                return None
        else:
            if any(x in measure for x in ("{","}","#")):
                return None
            head += ("\n decreases "+measure+",\n").encode()
    return (head+("{\n"+body+"\n}").encode()+raw[region.end_byte:]).decode()
