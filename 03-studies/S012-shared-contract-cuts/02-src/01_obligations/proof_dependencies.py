"""Bounded backward slices for lexical locals, guarded writes and loop backedges."""
from dataclasses import dataclass

import loop_call_preconditions as pre
import loop_obligations as loops

a = loops.syntax


def enclosing(node):
    while node is not None:
        yield node
        node = node.parent


def binding(name, use):
    """Identify a simple local by its declaration offset; parameters use the function scope."""
    for block in enclosing(use):
        if block.type == "function_item":
            break
        if block.type != "block":
            continue
        for child in reversed(block.named_children):
            if child.end_byte > use.start_byte:
                continue
            stmt = pre.unwrap_stmt(child)
            if stmt.type == "let_declaration" and a.txt(a.arg(stmt,"pattern")) == name:
                return stmt.start_byte
    return -1


def local_text(node):
    if node.type in loops.LOOPS | {"if_expression","match_expression"}:
        head = a.arg(node,"condition") or a.arg(node,"value")
        return node.type.split("_")[0] + " " + a.txt(head)
    return " ".join(a.txt(node).split())


def guards(node):
    result = []
    for arm in enclosing(node):
        branch = arm.parent
        if branch is None or branch.type != "if_expression":
            continue
        test = a.txt(a.arg(branch,"condition"))
        if arm == a.arg(branch,"consequence"):
            result.append(test)
        elif arm == a.arg(branch,"alternative"):
            result.append("!("+test+")")
    return result[::-1]


@dataclass
class Definition:
    name: str
    origin: int
    node: object
    reads: tuple
    loops: frozenset


class Definitions:
    def __init__(self, target):
        self.body = a.arg(target.node,"body")
        self.entries = []
        def visit(node):
            if node.type in {"closure_expression","function_item"}:
                return
            if node.type in {"let_declaration","assignment_expression","compound_assignment_expr"}:
                declare = node.type=="let_declaration"
                place = a.arg(node,"pattern" if declare else "left")
                value = a.arg(node,"value" if declare else "right")
                names = [n for n in a.walk(place) if n.type in ("identifier","self")] if place else []
                if names and value is not None:
                    name = a.txt(names[0])
                    reads = [a.txt(n) for n in a.walk(value) if n.type in ("identifier","self")]
                    if not declare and (place!=names[0] or node.type=="compound_assignment_expr"):
                        reads.append(name)
                    self.entries.append(Definition(name,node.start_byte if declare else binding(name,node),
                        node,tuple(dict.fromkeys(reads)),self.loop_ids(node)))
            for child in node.named_children:
                visit(child)
        visit(self.body)

    @staticmethod
    def loop_ids(node):
        return frozenset(n.start_byte for n in enclosing(node) if n.type in loops.LOOPS)

    def slice(self, name, use, limit=5):
        """Include may-writes from either branch and later iterations, within two def-use edges."""
        pending=[(name,use,0)]
        result=[]
        seen=set()
        for symbol,at,depth in pending:
            origin=binding(symbol,at)
            at_loops=self.loop_ids(at)
            relevant=[d for d in self.entries if d.name==symbol and d.origin==origin and
                      (d.node.end_byte<=at.start_byte or bool(d.loops&at_loops))]
            relevant.sort(key=lambda d:(d.node.start_byte!=origin,abs(d.node.start_byte-at.start_byte)))
            for d in relevant:
                if d.node.start_byte in seen:
                    continue
                seen.add(d.node.start_byte)
                result.append(d)
                if len(result)==limit:
                    return result
                if depth==0:
                    pending.extend((n,d.node,1) for n in d.reads if n!=symbol)
        return result

    def at(self, position):
        pos=min(max(self.body.start_byte,position),self.body.end_byte-1)
        return self.body.descendant_for_byte_range(pos,pos+1)
