"""Expose one normal-exit obligation and the slice of loop state connecting to it."""
import json

import loop_call_preconditions as pre
import loop_obligations as loops

a = pre.a


def backedge_exclusion(search, header, scope):
    # A top-level if with a terminating then-branch excludes that guard from
    # this backedge. Pull its test through the exact preceding assignments.
    body = pre.arg(header.loop, "body")
    for n in body.named_children:
        branch = pre.unwrap_stmt(n)
        if branch.type != "if_expression" or pre.arg(branch, "alternative") is not None:
            continue
        then = pre.arg(branch, "consequence")
        children = [pre.unwrap_stmt(c) for c in then.named_children if c.type not in a.SKIP]
        if not children or children[-1].type != "return_expression":
            continue
        try:
            cond = pre.spec_value(pre.arg(branch, "condition"), search, scope, {})
            expr, _ = pre.rewind(search, pre.prefix(header.loop, branch), cond, scope, {}, value_only=True)
        except ValueError:
            continue
        if len(expr) <= 320:
            return expr
    return ""


def select(goals, needs, scope):
    def related(goal, need):
        x = a.logic.words(goal.at_exit)
        y = a.logic.words(need.header) if need else set()
        return (len(x & y & scope.keys()), len(x & y))
    # Prefer a cursor-dependent lifting, then a call with shared actual operands.
    pairs = [(g, n) for g in goals for n in (needs or [None])]
    goal, need = max(pairs, key=lambda pair: (bool(pair[0].progress), related(*pair), -len(pair[0].at_exit)))
    return goal, need if related(goal, need)[0] else None


def build(search, header, goal, need, scope):
    body = pre.arg(header.loop, "body")
    ops = [("statement", c) for c in body.named_children if c.type not in a.SKIP]
    words = a.logic.words(goal.at_exit + " " + header.guard + " " + (need.header if need else ""))
    updates = []
    written = [pre.txt(pre.arg(n, "left")) for n in loops.own_nodes(body)
               if n.type in ("assignment_expression", "compound_assignment_expr")]
    if not any(n.type == "continue_expression" for n in loops.own_nodes(body)):
        for name in dict.fromkeys(written):
            if not scope.get(name) or name not in words:
                continue
            try:
                value, _ = pre.rewind(search, ops, name, scope, {}, value_only=True)
            except ValueError:
                continue
            if value != name and len(value) <= 230:
                updates.append((name, value))
            if len(updates) == 2:
                break
    if not (updates or need or goal.progress):
        return None, {}
    facts = [pre.txt(c) for c in a.j.clauses(search.target, "requires") if len(c.text) <= 230]
    facts = sorted((f for f in facts if a.logic.words(f) & words & scope.keys()),
                   key=lambda f: (-len(a.logic.words(f) & words), len(f)))
    body_need = need.header if need else ""
    # Terms come only from the selected obligation, guard, transition and premise.
    relevant = words | a.logic.words(" ".join(v for _, v in updates) + " " + " ".join(facts[:1]))
    names = sorted((k for k, t in scope.items() if t and k in relevant), key=lambda k:(k not in words,k))
    terms = {f"T{i}":(name, scope[name]) for i, name in enumerate(names[:7])}
    aliases = {name:label for label,(name,_) in terms.items()}
    def alias(formula):
        # The same capture-aware substitution is used on the way into the card.
        return pre.substitute(formula, aliases)
    if not terms:
        return None, {}
    try:
        card = dict(operands={k:{"source":v, "type":t} for k,(v,t) in terms.items()},
                    guard=alias(pre.txt(pre.arg(header.loop, "condition"))), when_guard_false=alias(goal.at_exit))
        if updates:
            card["next_on_backedge"] = {aliases[name]:alias(value) for name,value in updates if name in aliases}
        early = backedge_exclusion(search, header, scope)
        if early:
            # Render a repeated next-state term once across the transition and guard.
            for name,value in sorted(updates, key=lambda u:-len(u[1])):
                if name in aliases and not pre.IDENT.fullmatch(value):
                    early = early.replace(value, "next_" + aliases[name])
            card["false_on_fallthrough_backedge"] = alias(early)
        if body_need:
            card["needed_in_iteration"] = alias(body_need)
        if facts:
            card["at_function_entry"] = alias(facts[0])
    except ValueError:
        return None, {}
    prompt = ('Give one inductive loop relation that makes when_guard_false follow at normal exit. '
              'Use the displayed T operands. Relate progress already made to the remaining goal. '
              'An optional ?T operand allows same-type alternatives. Return JSON {"relation":"one Verus expression"}.\n'
              + json.dumps(card, ensure_ascii=False))
    return (prompt, terms) if len(prompt) <= 2200 else (None, {})
