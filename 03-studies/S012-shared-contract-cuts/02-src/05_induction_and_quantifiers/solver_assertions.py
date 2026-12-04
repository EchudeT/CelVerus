"""Dispatch arithmetic obligations to a Verus decision procedure using the visible contract."""
import re

from repository_derivation import join

j = join.j
WORD = re.compile(r"\b[A-Za-z_]\w*\b")
ARITHMETIC = re.compile(r"<<|>>|[%&|*/+<>=-]")
BITWISE = re.compile(r"<<|>>|(?<!&)&(?!&)|(?<!\|)\|(?!\|)|\^|%")


def assertions(decl):
    parameters = set(decl.params)
    clauses = [j.fs.text(n) for n in join.atoms(j.clauses(decl, "requires"))]
    result = []
    for node in join.atoms(j.clauses(decl, "ensures")):
        goal = j.fs.text(node)
        words = set(WORD.findall(goal))
        if node.type != "binary_expression" or not ARITHMETIC.search(goal):
            continue
        used = parameters & words
        if not used and not (words & set(decl.generics)) and not ("Self::" in goal and decl.generics):
            result.append(f"assert({goal}) by(compute);")
        elif used and BITWISE.search(goal) and all(
                re.fullmatch(r"[ui](?:8|16|32|64|128|size)", decl.params[k]) for k in used):
            assumptions = [c for c in clauses if set(WORD.findall(c)) & used]
            tail = " requires " + ", ".join(assumptions) if assumptions else ""
            result.append(f"assert({goal}) by(bit_vector){tail};")
    return list(dict.fromkeys(result))
