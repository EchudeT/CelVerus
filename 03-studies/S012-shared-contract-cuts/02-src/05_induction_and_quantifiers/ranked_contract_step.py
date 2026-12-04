"""Compile a local choice of predecessor and bridge into a checked induction step."""
from dataclasses import dataclass
import re

import recurrence_frames as frames
import obligation_contracts as contracts

p, fs = frames.p, frames.fs
INTEGER = {"nat", "int", "usize", "isize", "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64"}


@dataclass(frozen=True)
class Edge:
    guard: str
    rank: str
    changes: tuple
    unfold: str = ""


def clauses(target, key):
    return list(p.clause(target.node, key))


def applicable(cat, target):
    if target is None or target.mode != "proof" or target.result or not clauses(target, "ensures"):
        return False
    if any(re.match(r"(?:.*::)?Seq\s*<", ty) for ty in target.params.values()):
        return True
    names = set().union(*(contracts.symbols(n.text.decode()) for n in clauses(target, "ensures")))
    return any(d.mode == "spec" and not d.library and clauses(d, "decreases")
               for name in names for d in cat.byname.get(name, ()))


def edges(cat, target):
    params = target.params
    try:
        discovered = frames.discover(cat, target, frames.binding.TermTypes(cat, target), {"params": params})
    except (RecursionError, ValueError):
        discovered = []
    primary = []
    for row in discovered:
        if "," not in row["rank"]:
            primary.append(Edge(row["guard"], row["rank"], tuple(row["change"].items()), row["path"]))
    for name, ty in params.items():
        if re.match(r"(?:.*::)?Seq\s*<", ty):
            for op in ("drop_last", "drop_first"):
                primary.append(Edge(f"{name}.len() > 0", f"{name}.len()", ((name, f"{name}.{op}()"),)))
        elif ty in INTEGER:
            # A compound spec argument may shrink when just one of its summands shrinks.
            for goal in clauses(target, "ensures"):
                for call in p.rep.walk(goal):
                    if call.type != "call_expression" or name not in contracts.words(call.text.decode()):
                        continue
                    head, _ = p.call(call)
                    defs = [d for d in cat.byname.get(head.split("::")[-1].split(".")[-1], ())
                            if d.mode == "spec" and clauses(d, "decreases")]
                    if len(defs) == 1:
                        primary.append(Edge(f"{name} > 0", name, ((name, f"(({name} - 1) as {ty})"),)))
                        break
    unique = {}
    for edge in primary:
        key = (tuple((k, frames.binding.key(v)) for k,v in edge.changes), frames.binding.key(edge.rank))
        unique.setdefault(key, edge)
    ordered = list(unique.values())[:5]
    secondary = []
    for edge in ordered:
        for name, ty in params.items():
            if name in dict(edge.changes):
                continue
            if len(edge.changes)==1 and re.match(r"(?:.*::)?Seq\s*<", ty):
                tail = re.search(r"\.(drop_first|drop_last)\(\)$", edge.changes[0][1])
                if tail:
                    secondary.append(Edge(f"({edge.guard}) && {name}.len() > 0", edge.rank,
                                          (*edge.changes, (name, f"{name}.{tail[1]}()")), edge.unfold))
            elif ty in INTEGER:
                expression = f"(({name} - 1) as {ty})"
                secondary.append(Edge(f"({edge.guard}) && {name} > 0", edge.rank,
                                      (*edge.changes, (name, expression)), edge.unfold))
    return (ordered + secondary)[:8]


def aliases(target, edge):
    used = set(re.findall(r"\b\w+\b", target.node.text.decode()))
    result = {}
    for index, (param, _) in enumerate(edge.changes):
        name = "smaller" if index == 0 else "smaller_" + str(index + 1)
        while name in used:
            name += "_"
        result[param] = name
        used.add(name)
    return result


def render(node, env):
    return fs.replace(node, env)


def rank_query(target, edge):
    expr = fs.node(edge.rank)
    if expr is None or expr.has_error:
        raise ValueError("unparsed measure")
    next_rank = render(expr, dict(edge.changes))
    return f"if {edge.guard} {{ assert(0 <= ({next_rank}) && ({next_rank}) < ({edge.rank})); }}"


def components(target, edge):
    variables = aliases(target, edge)
    lets = [f"let {variables[k]} = {v};" for k,v in edge.changes]
    receiver = variables.get("self", "self") + "." if "self" in target.params else "Self::" if target.kind else ""
    args = ", ".join(variables.get(k, k) for k in target.params if k != "self")
    call = f"{receiver}{target.name}({args});"
    requires = [render(n, variables) for n in clauses(target, "requires") if contracts.words(n.text.decode()) & variables.keys()]
    posts = [render(n, variables) for n in clauses(target, "ensures")]
    return lets, call, requires, posts


def compile_plan(target, edge, slots, unfold, explicit):
    lets, call, _, posts = components(target, edge)
    lines = [f"reveal_with_fuel({edge.unfold}, 2);" if unfold and edge.unfold else "", slots.get("shared",""),
             f"if {edge.guard} {{", *lets, slots.get("before",""), call]
    if explicit:
        lines.extend("assert(" + post + ");" for post in posts)
    lines.extend([slots.get("after",""), "} else {", slots.get("base",""), "}"])
    return contracts.Plan("\n".join(filter(None, lines)), edge.rank)


def context(cat, target):
    forms = clauses(target,"ensures") + clauses(target,"requires")
    names = set().union(*(contracts.symbols(v.text.decode()) for v in forms))
    rows = []
    for name in sorted(names):
        for d in cat.byname.get(name, ()):
            if d.mode != "spec" or d is target or not p.arg(d.node, "body"):
                continue
            if d.library and not clauses(d,"decreases"):
                continue
            line = d.node.text.decode()
            if len(line) <= 1200 and line not in rows and sum(map(len, rows))+len(line) <= 2200:
                rows.append(line)
    return rows


def card(cat, target, available):
    header = target.node.text[:p.arg(target.node,"body").start_byte-target.node.start_byte].decode().strip()
    if len(header) > 2700:
        return None
    options = []
    for i, edge in available:
        lets, call, _, _ = components(target, edge)
        options.append(f"E{i} if {edge.guard}: {' '.join(lets)} {call} decreases {edge.rank}")
    return "\n".join(["Complete one induction bridge for this Verus contract. Choose one of the checked rows in an edge fence (e.g. E0).",
        "The compiler inserts the branch, let bindings, recursive call and decreases. In before and after fences supply only the local Verus steps needed immediately before and after that call. In a base fence handle the complementary branch. A shared fence runs before the split. Omit empty fences. Each filled fence contains statements in that scope.",
        header, *options, *context(cat, target)])


def local_card(target, edge, slots):
    lets, call, requires, posts = components(target, edge)
    return "\n".join(["Inside the chosen branch: "+edge.guard, *lets, "Before "+call, *requires,
                      "After the call you have", *posts, "Prove the original postcondition here.",
                      "Existing local steps", *(k+"\n"+v for k,v in slots.items())])


def read_reply(text, allowed, default=None):
    sections = contracts.engine.local.sections(text or "")
    edge_id = sections.get("edge","").strip()
    match = re.fullmatch(r"E(\d+)", edge_id, re.I)
    choice = int(match[1]) if match else default
    if choice not in allowed:
        return None
    result = {}
    for key in ("shared","before","after","base"):
        raw = sections.get(key,"").strip()
        if raw:
            if len(raw)>3000 or contracts.engine.local.clean_stmts(raw) is None:
                return None
            result[key] = raw
    return choice, result


def variants(target, edge, slots):
    seen = set()
    for unfold, explicit in ((True,False),(False,False),(True,True),(False,True)):
        plan = compile_plan(target,edge,slots,unfold,explicit)
        if plan not in seen:
            seen.add(plan)
            yield plan
