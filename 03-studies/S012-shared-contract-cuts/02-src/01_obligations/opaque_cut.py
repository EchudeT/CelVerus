"""Resolve hidden definitions on the dependency slice of a local proof obligation."""
from dataclasses import dataclass
from itertools import combinations
import json
import re

import induction_space
import scoped_receiver as core

a = core.prior.a
p, fs = a.p, a.fs


@dataclass
class Cut:
    frame: object
    paths: tuple
    symbols: tuple
    prompt: str


def is_opaque(decl):
    holder = decl.node.parent
    if holder.type != "declaration_with_attrs":
        return False
    return any(child.type == "attribute_item" and re.search(rb"\b(?:opaque|opaque_outside_module)\b", child.text)
               for child in holder.named_children if child != decl.node)


def find(cat, target):
    visible = a.j.visible_transport.Catalog(cat)
    cuts = []
    for frame in a.frames(cat, target):
        choices = {}
        for d, env, depth in frame.definitions:
            if not is_opaque(d):
                continue
            path = induction_space.reveal_path(visible, d, target)
            if not path or path in choices:
                continue
            body = p.arg(d.node, "body")
            try:
                text = a.rec.app.subst(body, env)
            except ValueError:
                continue
            overlap = len(a.words(frame.goal) & a.words(text))
            choices[path] = (overlap, depth, text, d.name)
        if not choices:
            continue
        keys = tuple(sorted(choices, key=lambda key: (-choices[key][0], choices[key][1], key))[:4])
        lines = ["Choose the hidden definitions needed for this local Verus goal. Return JSON "
                 '{"open":[0],"observe":"optional Boolean expression"}. Indices select a search subspace. '
                 "The compiler enumerates its subsets and checks all proofs.",
                 "Scope: " + ", ".join(k + ": " + v for k, v in frame.scope.items()),
                 "Goal: " + frame.goal, *("Given " + h for h in frame.facts[:4])]
        for i, key in enumerate(keys):
            lines.append(f"{i} {key}: " + choices[key][2][:450])
        cuts.append(Cut(frame, keys, tuple(choices[k][3] for k in keys), "\n".join(lines)))
    return cuts


def choices(text, width):
    for m in re.finditer(r'\{\s*"(?:open|observe)"\s*:', text):
        try:
            data, _ = json.JSONDecoder().raw_decode(text[m.start():])
        except ValueError:
            continue
        ids = data.get("open")
        if not isinstance(ids, list) or not all(type(i) is int and 0 <= i < width for i in ids):
            continue
        obs = data.get("observe", "")
        if obs and not core.prior.safe_formula(obs):
            continue
        return list(dict.fromkeys(ids)), obs
    return [], ""


def fragments(cut, selected, observation):
    # A reveal is lexical to the proof block. A top-level reveal also exposes the
    # definition when the SMT checker instantiates the original postcondition.
    variants = []
    for size in range(1, min(3, len(selected)) + 1):
        for subset in combinations(selected, size):
            reveal = "\n".join(f"reveal({cut.paths[i]});" for i in subset)
            variants.append(reveal)
            if observation:
                variants.append(a.wrap(cut.frame.bind, cut.frame.guards, cut.frame.goal,
                                       reveal + "\n" + core.prior.assertion(observation)))
    return a.distinct(variants)


def static_bodies(cuts):
    parts = [fragments(c, range(len(c.paths)), "") for c in cuts]
    if not parts:
        return []
    # Also combine one declaration per postcondition if several clauses are affected.
    return a.distinct([*parts[0], *(x for rest in parts[1:] for x in rest),
                       "\n".join(a.distinct(part[0] for part in parts))])
