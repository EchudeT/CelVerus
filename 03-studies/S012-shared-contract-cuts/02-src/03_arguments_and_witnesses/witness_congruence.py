"""Join a chosen witness instance to local evidence through one argument equality."""
from dataclasses import dataclass
import re

import ordinary_witnesses as base

fs,j,p = base.fs,base.j,base.j.p
selected = base.selected


class ScopedFocus(fs.Focus):
    def instantiate(self,decl,body,args):
        value = dict(zip(decl.params,args))
        # Self inside a callee's definition denotes its impl, even in a free caller.
        members = re.findall(rb"\bSelf::(\w+)",body.text)
        if members and decl.owner:
            paths = {path.rsplit("::",1)[0] for name in members
                     for d in self.cat.byname.get(name.decode(),()) if d.owner==decl.owner
                     and (path:=self.cat.call_owner(d,self.target)) and "::" in path}
            if len(paths)==1:
                owner, = paths
                # render substitutes these original leaves once, before caller arguments are inserted.
                return j.sr.render(body,{**{k:v if j.sr.IDENT.fullmatch(v) else "("+v+")"
                                            for k,v in value.items()},"Self":owner})
        return super().instantiate(decl,body,args)


def application(node):
    return base.syntax.obs.old.sl.project.guard.spec_application(node)


def gaps(goal, fact):
    a,b = fs.node(goal),fs.node(fact)
    for _ in range(4):
        if a is None or b is None:
            return
        left,right = application(a),application(b)
        if not left or not right or (left[0],left[2],len(left[1]))!=(right[0],right[2],len(right[1])):
            return
        different = [(x,y) for x,y in zip(left[1],right[1]) if j.form(x)!=j.form(y)]
        if len(different)!=1:
            return
        a,b = different[0]
        yield fs.text(a),fs.text(b)


def result_type(ctx, expr, scope):
    # An extracted method may return Self. Follow its receiver until a local has a known sort.
    for _ in range(5):
        typ = ctx.types.infer(expr,scope)
        if typ and typ!="Self":
            return typ
        node = fs.node(expr)
        app = application(node) if node is not None else None
        if not app or not app[2]:
            break
        path,args,_ = app
        candidates = [d for d in ctx.search.cat.byname.get(path.rsplit("::",1)[-1],()) if not d.library
                      and d.mode=="spec" and "self" in d.params and len(d.params)==len(args)]
        if not candidates or any(d.result!="Self" for d in candidates):
            break
        expr = fs.text(args[0])
    return ""


class Context:
    def __init__(self,search):
        self.search = search
        self.types = base.syntax.obs.old.binding.types.TermTypes(search.cat,search.target)
        self.foreign = {k for ds in search.cat.byname.values() for d in ds if not d.library for k in d.generics}
        self.foreign.difference_update(j.sr.words(str(search.target.params)) | set(search.target.generics) |
                                       j.sr.words(search.target.owner))
        self.equalities = []
        for d in search.cat.rules:
            if d is search.target or d.library or d.result or len(d.params)!=2:
                continue
            path = search.cat.call_owner(d,search.target)
            if not path:
                continue
            for post in j.clauses(d,"ensures"):
                sides = p.binary(post,"==") or p.binary(post,"=~=")
                if sides and {fs.text(n) for n in sides}==d.params.keys():
                    self.equalities.append((d,path,tuple(fs.text(n) for n in sides)))

    def calls(self,a,b,scope):
        actual = [result_type(self,v,scope) for v in (a,b)]
        for d,path,cols in self.equalities:
            declared = [d.params[c] for c in cols]
            if not all(actual) or any(x.split("<")[0]!=y.split("<")[0] and y not in d.generics
                                      for x,y in zip(actual,declared)):
                continue
            env = dict(zip(cols,(a,b)))
            yield j.ct.induction.branch.call_text(d.name if "self" in d.params else path,d.params,env)


def trigger_term(node):
    # Verus excludes binders and control flow even when nested inside a call argument.
    forbidden = j.sr.BINDERS | {"let_declaration","if_expression","match_expression","choose_expression"}
    return node is not None and node.type=="call_expression" and all(
        child.type not in forbidden and child.text!=b"choose" for child in p.rep.walk(node))


def edited(node, replacements):
    raw = node.text
    for child,value in sorted(replacements,key=lambda item:item[0].start_byte,reverse=True):
        lo,hi = child.start_byte-node.start_byte,child.end_byte-node.start_byte
        raw = raw[:lo]+value.encode()+raw[hi:]
    return raw.decode()


def local_trigger(raw, bind, used):
    node = fs.node(raw)
    if node is None or node.type!="call_expression" or not bind.keys()<=j.sr.words(raw):
        return "",raw
    if trigger_term(node):
        return "","#[trigger] "+raw
    forbidden = j.sr.BINDERS | {"block","if_expression","match_expression"}
    changes = []
    def visit(child):
        if not any(n.type in forbidden for n in p.rep.walk(child)):
            return
        if not (bind.keys() & j.sr.words(fs.text(child))):
            # Only hoist expressions, never paths, argument lists or field names.
            if child.type.endswith("_expression") or child.type=="block":
                name = "witness_trigger_"+str(len(changes))
                while name in used:
                    name += "_"
                used.add(name)
                changes.append((child,name))
                return
        if child.type=="call_expression":
            visit_call(child)
        elif child.type not in forbidden:
            for c in child.named_children:
                visit(c)
    def visit_call(call):
        fun = p.arg(call,"function")
        visit(p.arg(fun,"value") if fun.type=="field_expression" else fun)
        for arg in p.arg(call,"arguments").named_children:
            visit(arg)
    visit_call(node)
    if not changes:
        return "",raw
    expr = edited(node,changes)
    if not trigger_term(fs.node(expr)):
        return "",raw
    lets = "\n".join("let "+name+" = "+fs.text(child)+";" for child,name in changes)
    return lets+"\n","#[trigger] "+expr


class ScopedGoal(base.Goal):
    def wrap(self,code):
        used = set(self.reserved)
        for parent in reversed(self.path):
            if parent["kind"]=="forall":
                bind = {k:"" if j.sr.words(t) & self.foreign else t for k,t in parent["bind"].items()}
                lets,body = local_trigger(parent["body"],bind,used)
                code = lets+"assert forall |"+base.declarations(bind)+"| "+body+" by {\n"+code+"\n}"
            elif parent["kind"]=="implies":
                code = "if "+parent["guard"]+" {\n"+code+"\n}"
        if j.sr.words(code) & self.foreign:
            block = fs.parse_formula("{"+code+"}")
            if block is not None:
                edits = [(n,"_") for n in p.rep.walk(block) if n.type=="type_identifier" and fs.text(n) in self.foreign]
                if edits:
                    code = edited(block,edits)[1:-1]
        return code


@dataclass
class TransportPocket(base.Pocket):
    context: Context

    def transports(self,label):
        name = next(iter(self.goal.node["bind"]))
        result = {}
        for o in self.groups[label]:
            needed = base.subst(self.goal.node["body"],{name:o.value})
            calls = []
            for f in self.evidence[:12]:
                for a,b in gaps(needed,f):
                    calls.extend(self.context.calls(a,b,self.goal.scope))
            for call in dict.fromkeys(calls):
                derived = base.Option(o.setup+"\n"+call,o.value,o.guard)
                for support in (True,False):
                    result[self.body([derived],support)] = (self.body([o],support),call)
                if len(result)>=8:
                    break
            if len(result)>=8:
                break
        return result

    def candidates(self,label):
        return {**self.transports(label),**super().candidates(label)}


def analyze(search):
    pockets,n = base.analyze(search,ScopedFocus)
    if not pockets:
        return [],n
    ctx = Context(search)
    result = []
    for pk in pockets:
        g = ScopedGoal(pk.goal.node,pk.goal.path,pk.goal.scope)
        g.foreign = ctx.foreign
        g.reserved = j.sr.words(search.target.node.text.decode()) | set(g.scope)
        result.append(TransportPocket(g,pk.groups,pk.support,pk.evidence,ctx))
    return result,n
