"""Decode a single fenced relation object and reveal polymorphic methods at item scope."""
import re

import receiver_induction as prior

options, card = prior.options, prior.card


def frames(cat, target):
    result = prior.frames(cat, target)
    for f in result:
        step = f.method_step
        if step:
            # Verus expands reveal into an item. Refer to its generic definition;
            # a type parameter bound by the surrounding proof is outside that item's scope.
            owner = f.scope[step.receiver].partition("<")[0]
            step.reveal = owner + "::" + step.reveal.rsplit("::", 1)[-1]
    return result


def pieces(response):
    fence = chr(96) * 3
    blocks = re.findall(r"(?im)^\s*" + fence + r"json[ \t]*\r?\n(.*?)^\s*" + fence + r"[ \t]*$", response, re.S | re.M)
    if len(blocks) == 1:
        return prior.pieces(blocks[0].strip())
    return prior.pieces(response)
