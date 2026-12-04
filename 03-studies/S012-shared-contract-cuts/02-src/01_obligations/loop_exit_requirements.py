"""Project a normal while exit's function contract back through its continuation."""
from dataclasses import dataclass

import loop_call_preconditions as pre
import loop_obligations as loops

a = pre.a
arg, txt = pre.arg, pre.txt


@dataclass
class ExitGoal:
    postcondition: str
    result_value: str
    at_exit: str
    guarded: str
    progress: str
    substitutions: list


def continuation(target, loop):
    body = arg(target.node, "body")
    statement = loop
    while statement.parent is not None and statement.parent.type in ("expression_statement", "declaration_with_attrs"):
        statement = statement.parent
    if statement.parent != body:
        return None
    # A break can reach the continuation with a true guard. Nested or labelled
    # breaks are conservatively excluded; early function returns bypass this edge.
    if any(n.type == "break_expression" for n in a.walk(loop)):
        return None
    return [n for n in body.named_children if n.start_byte >= statement.end_byte and n.type not in a.SKIP]


def scalar_progress(goal, h, scope):
    condition = arg(h.loop, "condition")
    if condition is None or condition.type != "binary_expression":
        return ""
    left, op, right = loops.phase.binary(condition)
    if op not in ("!=", "<", ">"):
        return ""
    writes = {txt(arg(n, "left")) for n in loops.own_nodes(arg(h.loop, "body"))
              if n.type in ("assignment_expression", "compound_assignment_expr")}
    for cursor, end in ((txt(left), txt(right)), (txt(right), txt(left))):
        if cursor not in writes or end in writes or not scope.get(cursor) or scope.get(end) != scope[cursor]:
            continue
        # Substitution visits free identifier leaves and checks binders for capture.
        if end in scope and end in a.logic.words(goal):
            candidate = pre.substitute(goal, {end:cursor})
            if candidate != goal:
                return candidate
    return ""


def frame(search, h, goal, scope):
    """Carry one related caller assumption about unchanged locals across Verus loop isolation."""
    written = {txt(arg(n, "left")) for n in loops.own_nodes(arg(h.loop, "body"))
               if n.type in ("assignment_expression","compound_assignment_expr")}
    guard_names = a.logic.words(h.guard) & scope.keys()
    relevant = guard_names | (a.logic.words(goal.at_exit) & scope.keys())
    candidates = []
    for clause in a.j.clauses(search.target, "requires"):
        if len(clause.text) > 240:
            continue
        text = txt(clause)
        names = a.logic.words(text) & scope.keys()
        if names & written or not names & relevant:
            continue
        candidates.append((-len(names & guard_names), -len(names & relevant), len(text), text))
    return [min(candidates)[-1]] if candidates else []


def normal_exit(search, h, scope):
    if h.loop.type != "while_expression" or not h.guard:
        return []
    suffix = continuation(search.target, h.loop)
    if suffix is None:
        return []
    ret = arg(search.target.node, "return_type")
    binder = next((txt(c) for c in ret.named_children if c.type == "identifier"), "") if ret is not None and ret.type == "named_return_type" else ""
    result = None
    if suffix:
        last = pre.unwrap_stmt(suffix[-1])
        if last.type == "return_expression":
            result = next((n for n in last.named_children if n.type not in a.SKIP), None)
            suffix = suffix[:-1]
        elif suffix[-1].type != "expression_statement" and last.type != "let_declaration":
            result = last
            suffix = suffix[:-1]
    # Keep a single straight-line continuation. Effectful calls in the suffix
    # need their own state transition before facts can be carried through them.
    allowed = {"let_declaration", "assignment_expression", "compound_assignment_expr"}
    if any(pre.unwrap_stmt(n).type not in allowed or any(child.type in
           {"call_expression","if_expression","return_expression","reference_expression","macro_invocation"}
           for child in a.walk(n)) for n in suffix):
        return []
    if result is not None and any(n.type in {"if_expression","match_expression","block","macro_invocation",
                                             "assignment_expression","return_expression"} for n in a.walk(result)):
        return []
    local_names = {txt(arg(pre.unwrap_stmt(n), "pattern")) for n in suffix if pre.unwrap_stmt(n).type == "let_declaration"}
    guard = txt(arg(h.loop, "condition"))
    ops = [("statement", n) for n in suffix]
    goals = {}
    for clause in a.j.clauses(search.target, "ensures"):
        if len(clause.text) > 500:
            continue
        value = ""
        try:
            if binder and binder in a.logic.words(txt(clause)):
                if result is None:
                    continue
                value = pre.spec_value(result, search, scope, {})
            instantiated = pre.substitute(clause, {binder:value} if value else {})
            at_exit, substitutions = pre.rewind(search, ops, instantiated, scope, {})
            if a.logic.words(at_exit) & (local_names - scope.keys()):
                continue
            progress = scalar_progress(at_exit, h, scope)
        except ValueError:
            continue
        guarded = f"!({guard}) ==> ({at_exit})"
        if len(guarded) <= 620 and a.logic.expression(guarded):
            goals.setdefault(at_exit, ExitGoal(txt(clause), value, at_exit, guarded, progress, substitutions))
    return list(goals.values())
