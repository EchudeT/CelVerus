"""Compile a quantified transition premise to a witness match and branch-local proof actions."""
from collections import deque
from dataclasses import dataclass
from itertools import combinations, product
import json
import re

import partial_premise_application as m
import transition_slicing as sl

p, fs = m.p, m.fs


def call_symbols(node):
    return {p.call(q)[0].rsplit(".",1)[-1].rsplit("::",1)[-1] for q in p.rep.walk(node)
            if q.type=="call_expression"}


def reachable(search, owner, expr, depth):
    queue = deque([(owner,expr,0)])
    visited = set()
    while queue and len(visited)<80:
        caller,node,level = queue.popleft()
        yield node
        if level>=depth:
            continue
        for sub in p.rep.walk(node):
            if sub.type!="call_expression":
                continue
            hit = sl.decl_for(search.cat,caller,sub)
            if hit and hit[0].key not in visited:
                decl = hit[0]
                visited.add(decl.key)
                queue.append((decl,p.arg(decl.node,"body"),level+1))


def declared_fields(search, typ):
    root = search.target.node
    while root.parent:
        root = root.parent
    decls = [n for n in p.rep.walk(root) if n.type=="struct_item" and fs.text(p.arg(n,"name"))==typ]
    if len(decls)!=1:
        return set()
    return {fs.text(p.arg(f,"name")) for f in p.arg(decls[0],"body").named_children if f.type=="field_declaration"}


def read_slice(search, closures, fields):
    reads, symbols = set(),set()
    for raw in closures:
        for node in reachable(search,search.target,fs.node(raw),4):
            reads.update(fields & sl.field_reads(node))
            symbols.update(call_symbols(node))
    return reads,symbols


def write_slice(search,owner,expr,state):
    touched = set()
    for node in reachable(search,owner,expr,3):
        for sub in p.rep.walk(node):
            if sub.type!="struct_expression" or fs.text(sub.named_children[0]).split("::")[-1]!=state:
                continue
            for f in sub.named_children[-1].named_children:
                if f.type in ("field_initializer","shorthand_field_initializer"):
                    touched.add(fs.text(f.named_children[0]))
    return touched


@dataclass
class Arm:
    pattern: str
    expression: str
    writes: set
    options: list


@dataclass
class Action:
    relation: str
    code: str
    rank: tuple


def contract_actions(search,decl,step_index,variant,payload,actual,goal_symbols):
    """Join a lemma's event pattern with a branch, then enumerate remaining type-compatible actuals."""
    actions = []
    for rule in search.cat.rules:
        path = search.cat.call_owner(rule,search.target)
        if rule.library or rule is search.target or not path or len(rule.params)>8:
            continue
        needs = m.j.clauses(rule,"requires")
        posts = m.j.clauses(rule,"ensures")
        for premise in needs:
            hit = sl.decl_for(search.cat,rule,premise)
            if not hit or hit[0].key!=decl.key:
                continue
            args = hit[1]
            event = args[step_index]
            if event.type!="call_expression" or p.call(event)[0]!=variant or not payload:
                continue
            nested = p.call(event)[1]
            if len(nested)!=1:
                continue
            term = nested[0]
            bound = {}
            for i,(formal,value) in enumerate(zip(args,actual)):
                if i!=step_index and fs.text(formal) in rule.params:
                    bound[fs.text(formal)] = value
            pattern = ""
            if term.type=="identifier" and fs.text(term) in rule.params:
                bound[fs.text(term)] = payload
            elif term.type=="call_expression":
                ctor,sub = p.call(term)
                if len(sub)!=1 or fs.text(sub[0]) not in rule.params or not re.fullmatch(r"[\w:]+",ctor):
                    continue
                pattern = "if let "+ctor+"(event_value) = "+payload
                bound[fs.text(sub[0])] = "event_value"
            else:
                continue
            rest = [k for k in rule.params if k not in bound]
            domains = [[v for v,typ in search.target.params.items() if typ==rule.params[k]] for k in rest]
            for values in product(*domains):
                env = {**bound,**dict(zip(rest,values))}
                try:
                    guards = [fs.replace(n,env) for n in needs if n!=premise]
                    post = " && ".join(fs.replace(n,env) for n in posts)
                except ValueError:
                    continue
                call = m.j.ct.induction.branch.call_text(rule.name if "self" in env else path,rule.params,env)
                if rule.result:
                    call = "let event_result = "+call
                body = call if not guards else "if "+ " && ".join("("+v+")" for v in guards)+" {\n"+call+"\n}"
                if pattern:
                    body = pattern+" {\n"+body+"\n}"
                refs = set().union(*(call_symbols(n) for n in posts))
                # Scope already supplies concrete caller arguments. Word identity only breaks ties.
                score = (len(refs & goal_symbols),sum(k==e for k,e in env.items()),-len(body))
                actions.append(Action(post,body,score))
    return sorted(actions,key=lambda a:a.rank,reverse=True)


class EventProof:
    def __init__(self,search,app,arguments,relation,state,forms):
        self.state = state
        self.forms = []
        for f in forms:
            n = fs.node(f)
            names = list(m.j.sr.parameters(n.named_children[0]))
            parts = p.binary(n.named_children[-1],"==>")
            if len(names)!=2 or not parts:
                raise ValueError("expected a binary transition obligation")
            # The expression normalizer erases trigger attributes. The original source preserves
            # the annotated term selected by the repository author for this quantified premise.
            original=re.fullmatch(r"\s*forall\s*\|[^|]+\|\s*(.+?)\s*==>\s*(.+)",f,re.S)
            if not original:
                raise ValueError("unrecognized quantified premise")
            self.forms.append((names,original[1],original[2]))
        states = self.forms[0][0]
        if any(form[0]!=states for form in self.forms):
            raise ValueError("inconsistent state variables")
        source,params = sl.decl_for(search.cat,search.target,fs.node(app.bound[relation]))
        outer = sl.project.spec.simple(source)
        quant = outer.named_children[-1]
        if outer.type!="closure_expression" or quant.type!="quantifier_expression" or not fs.text(quant).startswith("exists"):
            raise ValueError("expected a transition defined by an existential witness")
        witness, = m.j.sr.parameters(quant.named_children[0]).items()
        event, self.event_type = witness
        applied = quant.named_children[-1]
        decl,args = sl.decl_for(search.cat,source,applied)
        match = sl.project.spec.simple(decl)
        if match.type!="match_expression":
            raise ValueError("missing event dispatch")
        self.selector = "proof_event"
        substitutions = dict(zip(source.params,map(fs.text,params)))
        substitutions.update(zip(m.j.sr.parameters(outer.named_children[0]),states))
        substitutions[event] = self.selector
        self.relation = fs.replace(applied,substitutions)
        actual = [fs.replace(n,substitutions) for n in args]
        ix = list(decl.params).index(fs.text(p.arg(match,"value")))
        if actual[ix]!=self.selector:
            raise ValueError("existential witness does not select the match")
        closures = [v for v in app.bound.values() if v.lstrip().startswith("|")]
        self.reads,self.symbols = read_slice(search,closures,declared_fields(search,state))
        self.closures = closures
        self.arms = []
        self.direct = {}
        for arm in p.arg(match,"body").named_children:
            if arm.type!="match_arm":
                continue
            pat = fs.text(p.arg(arm,"pattern"))
            hit = re.fullmatch(r"([\w:]+)(?:\((\w+)\))?",pat)
            if not hit:
                raise ValueError("unsupported event pattern")
            variant,payload = hit.groups()
            expr = p.arg(arm,"value")
            if payload:
                arm_env = dict(zip(decl.params,actual))
                arm_env.pop(list(decl.params)[ix])
                pattern = fs.node(fs.replace(expr,arm_env))
                for which,(_,condition,_) in enumerate(self.forms):
                    for atom in sl.project.guard.conjuncts(fs.node(condition)):
                        bound = {}
                        if m.aligned(pattern,atom,{payload},bound) and payload in bound:
                            self.direct[which] = (len(self.arms),payload,bound[payload])
            writes = write_slice(search,decl,expr,state)
            actions = contract_actions(search,decl,ix,variant,payload,actual,self.symbols)
            for idx,binder,val in self.direct.values():
                if idx==len(self.arms):
                    compare=binder+" == "+val
                    actions.append(Action(compare,"if "+compare+" { } else { }",(0,0,0)))
            # When the event and a distinguished argument have the same type, equality partitions
            # the branch into the target operation and an interfering operation.
            if payload:
                for sub in p.rep.walk(expr):
                    if sub.type!="call_expression":
                        continue
                    resolved = sl.decl_for(search.cat,decl,sub)
                    if not resolved:
                        continue
                    subdecl,subargs = resolved
                    for (k,typ),arg in zip(subdecl.params.items(),subargs):
                        if fs.text(arg)!=payload:
                            continue
                        for other,other_typ in app.decl.params.items():
                            if other_typ==typ and other in arguments and typ!="Self":
                                compare = payload+" == "+arguments[other]
                                actions.append(Action(compare,"if "+compare+" { } else { }",(0,0,0)))
            families = {}
            for a in actions:
                families.setdefault(a.relation,[]).append(a)
            options = [Action(rel,"\n".join(dict.fromkeys(a.code for a in group[:3])),group[0].rank)
                       for rel,group in families.items()]
            self.arms.append(Arm(pat,fs.text(expr),writes,options[:4]))
        if not 2<=len(self.arms)<=32:
            raise ValueError("event-domain bound")

    def quantified(self,which,actions=None,active=None):
        names,guard,goal = self.forms[which]
        prefix = "assert forall |"+", ".join(n+": "+self.state for n in names)+"| "+guard+" implies "+goal+" by {\n"
        choose = "let "+self.selector+" = choose|"+self.selector+": "+self.event_type+"| "+self.relation+";"
        branches = []
        for i,a in enumerate(self.arms):
            direct = self.direct.get(which)
            if direct and direct[0]!=i:
                continue
            body = ""
            if active is not None and i not in active:
                body = "assume(false);"
            else:
                # A slice only proposes a frame equality. Both truth values enter the proof.
                equal = " && ".join(names[0]+"."+f+" == "+names[1]+"."+f for f in sorted(self.reads-a.writes))
                prove = "assert({ "+goal+" });"
                extra = (actions or {}).get(i,"").replace(" { } else { }"," { "+prove+" } else { "+prove+" }")
                body = extra+"\n"+("if "+equal+" { "+prove+" } else { "+prove+" }" if equal else prove)
            if direct:
                _,payload,value=direct
                witness=self.relation.replace(self.selector,a.pattern)
                return prefix+"let "+payload+" = "+value+";\nassert("+witness+");\n"+body+"\n}"
            branches.append(a.pattern+" => {\n"+body+"\n},")
        return prefix+choose+"\nmatch "+self.selector+" {\n"+"\n".join(branches)+"\n}\n}"

    def ranked_arms(self):
        candidates = [(i,a) for i,a in enumerate(self.arms) if a.options]
        ranked = sorted(candidates,key=lambda e:(max(a.rank[0] for a in e[1].options),
                        len(e[1].writes & self.reads),len(e[1].options)),reverse=True)
        return [i for i,_ in ranked]

    def prompt(self,index):
        arm = self.arms[index]
        lines = ['Choose the relation needed in this event for reaching or preserving the target. Return {"id":1}.',
                 "Event "+arm.pattern+" -> "+arm.expression[:170],
                 "State fields read: "+", ".join(sorted(self.reads))+"; writes observed: "+", ".join(sorted(arm.writes))]
        lines.extend(label+v[:330] for label,v in zip(("Before: ","After: "),self.closures))
        for i,opt in enumerate(arm.options,1):
            lines.append(str(i)+". "+opt.relation[:230])
        return "\n".join(lines)

    def options(self,index):
        if index is None:
            return []
        opts=self.arms[index].options
        return [(ids,"\n".join(opts[k].code for k in ids))
                for size in (1,2) for ids in combinations(range(len(opts)),size)]


def selected(answer,count):
    try:
        key=json.loads(answer)["id"]
        if type(key) is int and 1<=key<=count:
            return key-1
    except (ValueError,KeyError,TypeError):
        return None
