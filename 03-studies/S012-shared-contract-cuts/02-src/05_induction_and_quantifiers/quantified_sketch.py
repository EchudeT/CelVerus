"""Enumerate SMT trigger covers and extensional equality obligations in a model's own proof."""
from itertools import islice

import contract_sketch as sketch
import scoped_triggers

p = sketch.p
HEAD = b"verus! { proof fn sketch() {\n"


def bindings(node):
    params = next((c for c in node.named_children if c.type=="closure_parameters"),None)
    if params is None:
        return []
    names = []
    for param in params.named_children:
        ident = p.arg(param,"pattern") if param.type=="parameter" else param
        if ident is None or ident.type!="identifier":
            return []
        names.append(ident.text.decode())
    return names


def variants(body):
    data = body.encode()
    root = p.rep.syntax().parse(HEAD+data+b"\n} }").root_node
    trigger_edits, equals = [], []
    for n in p.rep.walk(root):
        if n.type in ("quantifier_expression","closure_expression"):
            if n.type=="closure_expression" and n.parent.type!="assert_forall_expression":
                continue
            formula = p.arg(n,"body")
            names = bindings(n)
            if not names or formula is None or b"trigger" in n.text:
                continue
            covers = scoped_triggers.trigger_covers(dict(bind=names,body=formula.text.decode()),whole_calls=True)
            if covers:
                pos = formula.start_byte-len(HEAD)
                trigger_edits.append((pos,[("#![trigger "+", ".join(c)+"] ").encode() for c in covers]))
        if n.type=="assert_expression":
            eq = next((c for c in n.named_children if c.type=="binary_expression"),None)
            if eq is not None and (op:=p.arg(eq,"operator")) is not None and op.text==b"==":
                # Stronger relations appear only in new assertions; final caller and original specs are immutable.
                equals.append(op.start_byte-len(HEAD))
    def edit(inserts,positions):
        changed = data
        ops = [(pos,pos,txt) for pos,txt in inserts]+[(pos,pos+2,b"=~=") for pos in positions]
        for lo,hi,txt in sorted(ops,reverse=True):
            changed = changed[:lo]+txt+changed[hi:]
        return changed.decode()
    yielded = set()
    def proposals():
        yield body
        if equals:
            yield edit([],equals)
        # Share a cover policy across quantifiers. Depth-first products spend
        # their budget on one binder; synchronized levels reach every binder immediately.
        for level in range(max((len(c) for _,c in trigger_edits),default=0)):
            cover = [(pos,c[min(level,len(c)-1)]) for pos,c in trigger_edits]
            yield edit(cover,[])
            if equals:
                yield edit(cover,equals)
        for pos,covers in trigger_edits:
            for c in covers:
                yield edit([(pos,c)],[])
        for pos in equals:
            yield edit([],[pos])
    for candidate in islice(proposals(),48):
        if candidate not in yielded:
            yielded.add(candidate)
            yield candidate
