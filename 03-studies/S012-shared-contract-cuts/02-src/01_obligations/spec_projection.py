"""Instantiate visible spec calls at the caller and compile a local choice into a proof hole."""
from dataclasses import dataclass
from itertools import islice
import re

import focused_specs as fs
import guarded_induction as guard
import interface_specialization as spec
import proof_sketch_join as sketch

p = guard.p
MARK = "Choose a local relation from the applied specifications."


@dataclass(frozen=True)
class Option:
    call: str
    expression: str
    role: str


def qualified_binders(node, root, keep_guards=False):
    """Close projected conditions over enclosing forall variables; skip other local scopes."""
    binders = []
    while node != root:
        child, node = node, node.parent
        if node is None or node.type in ("closure_expression", "match_arm", "let_declaration", "block"):
            return None
        if node.type == "quantifier_expression":
            params = next((c for c in node.named_children if c.type == "closure_parameters"), None)
            if params is None or not node.text.lstrip().startswith(b"forall"):
                return None
            binders.append("forall"+fs.text(params))
        if keep_guards and node.type=="binary_expression" and b"==>" in (c.text for c in node.children if not c.is_named):
            if p.arg(node,"right")==child:
                binders.append("("+fs.text(p.arg(node,"left"))+") ==>")
    return list(reversed(binders))


def instance(evidence, target, call):
    app = guard.spec_application(call)
    if not app:
        return
    path, actuals, method = app
    if any(len(n.text)>400 for n in actuals):
        return
    if method:
        receiver = fs.text(actuals[0])
        ty = target.owner if receiver == "self" else target.params.get(receiver, "")
        owner = ty.lstrip("& ").removeprefix("mut ").split("<")[0].split("::")[-1]
        candidates = [d for d in evidence.cat.byname.get(path,()) if owner and not d.library and d.mode=="spec"
                      and d.owner.split("<")[0].split("::")[-1]==owner and "self" in d.params
                      and len(d.params)==len(actuals)]
        decl = candidates[0] if len(candidates)==1 else None
    else:
        decl = guard.resolve(evidence.cat,target,path,len(actuals),False)
    if not decl:
        return
    body = p.arg(decl.node,"body")
    if body is None:
        return
    if decl.module != target.module:
        header = decl.node.text[:body.start_byte-decl.node.start_byte]
        if not (decl.public and re.search(rb"\bopen\b",header) and evidence.cat.call_owner(decl,target)):
            return
    leaf = spec.simple(decl)
    if leaf is None or len(leaf.text)>2400:
        return
    if any(n.type in ("let_declaration","match_arm","macro_invocation") for n in p.rep.walk(leaf)):
        return
    env = dict(zip(decl.params, map(fs.text,actuals)))
    return decl,leaf,env


def fragments(call, decl, leaf, env):
    """Every emitted expression has Boolean intent; proof search checks both type and truth."""
    cond = p.arg(leaf,"condition") if leaf.type=="if_expression" else None
    if cond is not None:
        yield fs.replace(cond,env)
    if decl.result=="bool":
        for part in islice(guard.conjuncts(leaf),8):
            implication = p.binary(part,"==>")
            if implication:
                yield fs.replace(implication[0],env)
            yield fs.replace(part,env)
    else:
        parent = call.parent
        if parent is not None and any(p.binary(parent,op) for op in ("==","!=","<","<=",">",">=")):
            left = call.start_byte-parent.start_byte
            right = call.end_byte-parent.start_byte
            yield (parent.text[:left]+b"("+fs.replace(leaf,env).encode()+b")"+parent.text[right:]).decode()


def options(evidence, target, *, keep_guards=False):
    roots = [(role,root) for role in ("ensures","requires") for root in p.clause(target.node,role)]
    goal_words = sketch.proof.local.words(" ".join(fs.text(n) for role,n in roots if role=="ensures"))
    candidates = {}
    for role,root in roots:
        for call in islice((n for n in p.rep.walk(root) if n.type=="call_expression"),32):
            binders = qualified_binders(call,root,keep_guards)
            resolved = instance(evidence,target,call) if binders is not None else None
            if not resolved:
                continue
            try:
                for expr in fragments(call,*resolved):
                    expr = " ".join(expr.split())
                    for binder in reversed(binders):
                        expr = binder+" ("+expr+")"
                    if len(expr)>360 or expr in ("true","false",fs.text(call)) or not sketch.proof.boolean(expr):
                        continue
                    words = sketch.proof.local.words(expr)
                    key = (-int(role=="ensures"),-len(words & goal_words),len(expr))
                    op = Option(fs.text(call),expr,role)
                    if expr not in candidates or key<candidates[expr][0]:
                        candidates[expr] = (key,op)
            except ValueError:
                # The existing capture-avoiding substitution refuses shadowed binders.
                continue
    ranked = [op for _,op in sorted(candidates.values(),key=lambda x:x[0])]
    first = {}
    for op in ranked:
        first.setdefault(op.call,op)
    return list(dict.fromkeys([*first.values(),*ranked]))[:3]


class ProjectionBook(sketch.Book):
    def __init__(self):
        super().__init__()
        self.choices = {}
        self.offered = False

    def cards(self,raw,target,evidence,read="",previous="",observation=""):
        self.choices = {}
        if self.offered or read or previous:
            return super().cards(raw,target,evidence,read,previous,observation)
        self.offered = True
        entries = options(evidence,target)
        if not entries:
            return super().cards(raw,target,evidence,read,previous,observation)
        self.choices = {"P"+str(i):op.expression for i,op in enumerate(entries,1)}
        header = raw[target.node.start_byte:p.arg(target.node,"body").start_byte].decode().strip()
        if len(header)>3300:
            self.choices = {}
            return super().cards(raw,target,evidence,read,previous,observation)
        hints = []
        for key,op in zip(self.choices,entries):
            hints.append(f"{key} ({op.role}, {op.call}) = {op.expression}")
        focus = " ".join(op.expression for op in entries)
        names = [e.path for e in evidence.index.select(focus,6,1600) if "proof fn " in e.text]
        return "\n".join([MARK, header, *hints,
            "Put one ID in a cut fence for an intermediate assertion, or a case fence for a case split. "
            "Optionally put the missing step in derive/use or then/else fences. The prover instantiates "
            "and checks the whole function. If another relation is needed, give a plan or read fence.",
            *(["Visible lemmas: "+", ".join(names[:4])] if names else [])])

    def add(self,data,key):
        edits = dict(data)
        for field in ("cut","case"):
            token = edits.get(field,"").strip()
            if token in self.choices:
                edits[field] = self.choices[token]
                self.selected(key,field,token,edits[field])
            elif re.fullmatch(r"P[0-9]+",token):
                edits.pop(field)
        super().add(edits,key)

    def selected(self,key,field,token,expression):
        pass
