"""Local proof-rule synthesis from visible contracts. No task or repository identifiers."""
from dataclasses import dataclass
from itertools import product
import re

import contract_relation_schemas as schema
import local_cut_search as local
from witness_splice import replace_without_capture

j, p, fs, sr = schema.j, schema.p, schema.fs, schema.sr
BUDGET = 6
MAX_SITES = 2
SLOT_LIMIT = 4
# This statement alphabet is shared by candidate costing and the inverse corpus audit.
STATEMENTS = {"assert_expression": "assert", "call_expression": "call",
              "assert_forall_expression": "forall", "if_expression": "guard"}
BLOCK_OPS = {"forall", "guard"}
IGNORED = {"line_comment", "block_comment", "empty_statement"}
WORD = re.compile(r"\b[A-Za-z_]\w*\b")


def children(n):
    return [c for c in n.named_children if c.type not in IGNORED]


def measure(block):
    """Cost projection on proof statements; expressions are opaque to this measurement."""
    count, unknown = 0, set()
    for statement in children(block):
        node = statement
        while node.type in ("expression_statement", "declaration_with_attrs") and len(children(node)) == 1:
            node = children(node)[0]
        if node.type in IGNORED or (node.type == "declaration_with_attrs" and not children(node)):
            continue
        op = STATEMENTS.get(node.type)
        if op is None:
            unknown.add(node.type)
            continue
        count += 1
        if op in BLOCK_OPS:
            blocks = [c for c in children(node) if c.type == "block"]
            if len(blocks) != 1 or p.arg(node, "alternative") is not None:
                unknown.add("alternative_or_missing_block")
            for inner in blocks:
                cost, bad = measure(inner)
                count += cost
                unknown.update(bad)
    return count, unknown


def pure(raw):
    """Accept a single logical expression. Verus resolves its names and types."""
    if not isinstance(raw, str) or len(raw) > 460 or re.search(
        r'[;{}#$"\\]|//|/\*|\b(?:assume|admit|axiom|unsafe|external_body|exec|return|proof|assert|unimplemented|reveal)\b', raw
    ):
        return None
    n = fs.node(raw)
    if n is None:
        return None
    allowed = {"identifier", "self", "type_identifier", "field_identifier", "primitive_type", "integer_literal",
               "boolean_literal", "scoped_identifier", "scoped_type_identifier", "parenthesized_expression",
               "call_expression", "field_expression", "index_expression", "binary_expression", "unary_expression",
               "quantifier_expression", "choose_expression", "closure_parameters", "parameter", "arguments",
               "type_cast_expression", "generic_type", "type_arguments", "generic_function", "view_expression"}
    if any(c.is_named and c.type not in allowed for c in p.rep.walk(n)):
        return None
    return n


def short(expr):
    return " ".join(expr.split())


@dataclass
class Site:
    goal: str
    scope: dict
    bind: dict
    guards: list
    facts: list
    lemmas: list
    definitions: list
    slots: dict
    pattern: tuple
    terms: list
    card: str


def build(cat, target):
    if target is None or target.mode != "proof" or target.result:
        return [], None
    cat = j.visible_transport.Catalog(cat)
    rows = list(schema.old.observations(cat, target, size=schema.token_count, post_limit=600, goal_limit=110, reserved=set()))
    sites = []
    for scope, bind, guards, goal, context in sorted(rows, key=lambda r: (not bool(r[1]), schema.token_count(r[3]))):
        root = fs.node(goal)
        if root is None or root.has_error:
            continue
        # First-occurrence ordering survives renaming of the caller's parameters.
        used = list(dict.fromkeys(v for v in WORD.findall(goal) if v in scope))
        slots = {"V"+str(i): k for i,k in enumerate(used)}
        if not slots or set(slots) & set(WORD.findall(" ".join([goal,*context]))):
            continue
        aliases = {v:k for k,v in slots.items()}
        goal_pattern = sr.render(root, aliases)
        pattern = j.form(fs.node(goal_pattern), slots)
        ranked = sorted(schema.atomic_facts(context), key=lambda f:(-len(set(WORD.findall(goal)) & set(WORD.findall(f))), schema.token_count(f)))
        facts = [f for f in ranked if schema.token_count(f)<=100][:4]
        lemmas = local.shortlist(cat, target, goal)[:3]
        defs = []
        for name in dict.fromkeys(WORD.findall(" ".join([goal,*facts]))):
            ds = [d for d in cat.byname.get(name,()) if d.mode=="spec" and not d.library and p.arg(d.node,"body")
                  and (d.module==target.module or (cat.call_owner(d,target) and "open" in p.header(d).split()))]
            if len(ds)==1:
                d=ds[0]
                b=fs.text(p.arg(d.node,"body"))
                if len(b)<=240 and "unimplemented!" not in b:
                    defs.append(d.name+"("+", ".join(d.params)+") = "+b)
            if len(defs)>=2:
                break
        pool = list(dict.fromkeys([*used,*scope,*(fs.text(n) for f in [goal,*facts] if (tree:=fs.node(f)) is not None
                                 for n in j.subterms(tree) if schema.token_count(n.text)<=16 and pure(fs.text(n)) is not None)]))
        lines = ['Write one reusable local proof rule. Return JSON {"steps":[{"cut":"Boolean formula"} or {"use":0,"args":["?"]}]}. At most two ordered steps. A cut may quantify a fresh variable. ? enumerates an argument. Use V slots for caller variables in steps. Give an intermediate fact or a helpful call.',
                 "Goal "+goal_pattern, "Slots "+", ".join(k+": "+scope[v] for k,v in slots.items())]
        def abstract(expr):
            node=fs.node(expr)
            if node is None:
                return expr
            try:
                return sr.render(node,aliases)
            except ValueError:
                return expr
        for i,d in enumerate(lemmas):
            lines.append(f'{i} {d["path"]}('+", ".join(k+": "+v for k,v in d["types"].items())+") ensures "+d["goal"])
        for f in facts:
            line="Given "+abstract(f)
            if len("\n".join([*lines,line]))<=1950:
                lines.append(line)
        for d in defs:
            if len("\n".join([*lines,d]))<=2200:
                lines.append(d)
        if len("\n".join(lines))>2200:
            continue
        sites.append(Site(goal,scope,bind,guards,facts,lemmas,defs,slots,pattern,pool,"\n".join(lines)))
        if len(sites)==MAX_SITES:
            break
    return sites, schema.Relations(cat,target,structural=True) if sites else None


def rule(site, response):
    if not isinstance(response,dict) or not isinstance(response.get("steps"),list):
        return None
    steps=[]
    for step in response["steps"][:2]:
        if not isinstance(step,dict):
            return None
        if set(step)=={"cut"} and pure(step["cut"]) is not None:
            steps.append(("cut",step["cut"]))
        elif set(step)=={"use","args"} and type(step["use"]) is int and 0<=step["use"]<len(site.lemmas):
            d=site.lemmas[step["use"]]
            args=step["args"]
            if not isinstance(args,list) or len(args)!=len(d["formal"]) or args.count("?")>2 or any(a!="?" and pure(a) is None for a in args):
                return None
            steps.append(("call",d["path"],tuple(args)))
        else:
            return None
    if not steps:
        return None
    return (site.pattern, tuple(site.scope[v] for v in site.slots.values()), tuple(steps))


def instantiate(site, learned):
    pattern, types, steps = learned
    if pattern!=site.pattern or types!=tuple(site.scope[v] for v in site.slots.values()):
        return []
    options=[]
    for step in steps:
        try:
            if step[0]=="cut":
                cut=replace_without_capture(pure(step[1]),site.slots)
                options.append([("cut",cut)])
            else:
                d=next((d for d in site.lemmas if d["path"]==step[1]),None)
                if d is None:
                    return []
                domains=[]
                for k,value in zip(d["formal"],step[2]):
                    if value=="?":
                        expected=d["types"][k]
                        ranked=sorted(site.terms,key=lambda t:(site.scope.get(t)!=expected,t not in site.scope))
                        domains.append([t for t in ranked if schema.app.type_ok(expected,t,site.scope,None)][:SLOT_LIMIT])
                    else:
                        domains.append([replace_without_capture(pure(value),site.slots)])
                calls=[]
                for args in product(*domains):
                    path=d["path"]
                    if "self" in d["formal"]:
                        call="("+args[0]+")."+path.split("::")[-1]+"("+", ".join(args[1:])+");"
                    else:
                        call=path+"("+", ".join(args)+");"
                    calls.append(("call",call))
                options.append(calls)
        except ValueError:
            return []
    return list(product(*options))


def wrap(bind,guards,goal,inner):
    if bind:
        condition=" && ".join("("+g+")" for g in guards)
        return sr.introduced(sr.Quant(bind,condition,goal,()),inner),1
    if guards:
        return "if "+" && ".join("("+g+")" for g in guards)+" {\n"+inner+"\n}",1
    return inner,0


def cut_options(expr, site, index):
    yield "assert(("+expr+"));",1
    n=fs.node(expr)
    if n is None:
        return
    for bind,guards,atom in j.split(n):
        if bind.keys() & site.scope.keys():
            continue
        gs=list(map(fs.text,guards))
        goal=fs.text(atom)
        calls=index.instances(goal,[*gs,*site.facts],{**site.scope,**bind})
        for call in [None,*calls[:2]]:
            if call is None and not bind:
                continue
            line=call.call if call else ""
            inner,cost=wrap(bind,gs,goal,line)
            # Splitting may show only one conjunct. Keep the exact proposed cut.
            yield inner+"\nassert(("+expr+"));",cost+int(bool(call))+1


def site_plans(site,index,rules):
    direct=index.instances(site.goal,site.facts,site.scope)
    static=[()]
    for inst in direct:
        static.append((("call",inst.call),))
        for need in inst.needs:
            if need not in site.facts and pure(need) is not None:
                static.append((("cut",need),("call",inst.call)))
    proposed=[seq for r in rules for seq in instantiate(site,r)]
    for seq in dict.fromkeys([*proposed,*static]):
        options=[]
        cuts=[]
        for kind,value in seq:
            if kind=="call":
                options.append([(value,1)])
            else:
                cuts.append(value)
                options.append(list(cut_options(value,site,index)))
        tails=[("",0)]
        if cuts:
            tails.extend((r.call,1) for r in index.instances(site.goal,[*cuts,*site.facts],site.scope)[:2])
        for parts in product(*options,tails):
            inner="\n".join(line for line,_ in parts if line)
            body,extra=wrap(site.bind,site.guards,site.goal,inner)
            cost=sum(c for _,c in parts)+extra
            if body and cost<=BUDGET:
                yield body,cost


def candidates(sites,index,rules):
    """Enumerate all products of zero or one plan per site within the cost bound."""
    options=[list(dict.fromkeys([("",0),*site_plans(site,index,rules)])) for site in sites]
    layers={}
    for combo in product(*options):
        cost=sum(n for _,n in combo)
        if cost>BUDGET or not cost:
            continue
        body="{\n"+"\n".join(b for b,_ in combo if b)+"\n}"
        layers[body]=min(cost,layers.get(body,cost))
    return sorted(layers.items(),key=lambda pair:pair[1])
