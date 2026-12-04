"""Compile a local Verus proof sketch at a byte span owned by the original target."""
from dataclasses import dataclass, field
from hashlib import sha256
from itertools import islice, product
import json
import re

import open_obligation as logic
import partial_premise_application as applications
import trigger_preserving_factor as triggers

p, j = logic.p, applications.j
arg = p.arg
walk = p.rep.walk
SKIP = {"line_comment","block_comment","attribute_item","inner_attribute_item"}


def txt(node):
    return node.text.decode() if node is not None else ""


def unique(items):
    return list(dict.fromkeys(items))


def brief(node):
    # Display a full short statement, or the complete guard of a compound statement.
    if node is None:
        return ""
    source = txt(node)
    if len(source)<=520:
        return source.strip()
    return next((txt(c) for n in walk(node) if (c:=arg(n,"condition")) is not None and len(c.text)<=360),"")


@dataclass
class Site:
    kind: str
    start: int
    end: int
    syntax: str
    scope: dict
    goals: tuple
    rank: int
    previous: str = ""
    shape: str = ""
    fields: dict = field(default_factory=dict)
    head: str = ""

    @property
    def key(self):
        return (self.kind,self.start,self.end,self.head)


def bound_params(params):
    result = {}
    for k,t in params.items():
        pattern = re.fullmatch(r"(?:Ghost|Tracked)\((\w+)\)",k)
        if pattern:
            result[pattern[1]] = t.partition("<")[2].removesuffix(">")
        elif k.isidentifier():
            result[k] = t
    return result


def lexical_env(site, pos, params):
    local = {}
    current = site
    while current is not None and current.type!="function_item":
        if current.type=="block":
            for child in reversed(current.named_children):
                if child.end_byte>pos:
                    continue
                let = child.named_children[-1] if child.type=="declaration_with_attrs" and child.named_children else child
                if let.type=="let_declaration" and (name:=txt(arg(let,"pattern"))).isidentifier():
                    local.setdefault(name,txt(arg(let,"type")))
        current = current.parent
    return {**params,**local}


def records(target, names):
    if not names:
        return {}
    root = target.node
    while root.parent is not None:
        root = root.parent
    result = {}
    for node in walk(root):
        if node.type=="struct_item" and (name:=txt(arg(node,"name"))) in names:
            body = arg(node,"body")
            fields = {txt(arg(f,"name")):txt(arg(f,"type")) for f in (walk(body) if body else ())
                      if f.type=="field_declaration"}
            # Ambiguous short paths are left to the model and type checker.
            result[name] = fields if name not in result else {}
    return result


def callee_needs(search,stmt):
    for call in (n for n in walk(stmt) if n.type=="call_expression"):
        fun,args = arg(call,"function"),arg(call,"arguments")
        if fun is None or args is None:
            continue
        method = fun.type=="field_expression"
        name = txt(arg(fun,"field" if method else "name")) or txt(fun)
        actual = ([txt(arg(fun,"value"))] if method else [])+[txt(n) for n in args.named_children if n.type not in SKIP]
        decls = [d for d in search.cat.byname.get(name,()) if not d.library and d is not search.target
                 and len(d.params)==len(actual) and d.mode in ("exec","proof")]
        if len(decls)==1:
            d, = decls
            env = dict(zip(d.params,actual))
            if any(not k.isidentifier() or len(v)>400 for k,v in env.items()):
                continue
            needs = tuple(logic.fs.replace(n,env) for n in j.clauses(d,"requires"))
            if needs:
                return needs
    return ()


def sites(search):
    target = search.target
    body = arg(target.node,"body")
    params = bound_params(target.params)
    posts = tuple(txt(n) for n in j.clauses(target,"ensures"))
    if target.mode=="proof":
        out = []
        if body.text.strip(b"{} \r\n\t"):
            return out
        for goal in posts:
            if head:=triggers.quantified_head(goal):
                n = logic.fs.node(goal)
                bind = next((c for c in n.named_children if c.type=="closure_parameters"),None)
                scope = {**params,**(j.sr.parameters(bind) if bind else {})}
                out.append(Site("forall",body.end_byte-1,body.end_byte-1,"",scope,(goal,),3,head=head))
        return out
    if target.mode!="exec":
        return []
    out = []
    for block in (n for n in walk(body) if n.type=="block"):
        ancestor = block.parent
        while ancestor and ancestor!=target.node and ancestor.type not in ("proof_block","function_item","closure_expression"):
            ancestor = ancestor.parent
        if ancestor!=target.node:
            continue
        nodes = [n for n in block.named_children if n.type not in SKIP]
        for i,node in enumerate(nodes):
            stmt = node.named_children[-1] if node.type=="declaration_with_attrs" and node.named_children else node
            previous = brief(nodes[i-1]) if i else ""
            env = lexical_env(block,node.start_byte,params)
            val = arg(stmt,"value")
            if stmt.type=="let_declaration" and val is not None and any(k.type in ("ghost","tracked") for k in stmt.children):
                rank = 90 if re.fullmatch(r"(?:[\w:]+::)?(?:arbitrary|proof_from_false)\s*\(\s*\)",txt(val)) else 8
                out.append(Site("value",val.start_byte,val.end_byte,brief(stmt),env,posts,rank,previous,txt(arg(stmt,"type"))))
            rank = 18 if i==len(nodes)-1 and block==body else 12
            statement = brief(node)
            needs = callee_needs(search,stmt) if statement else ()
            out.append(Site("before",node.start_byte,node.start_byte,statement,env,needs or posts,
                            rank+12*bool(needs),previous))
        if nodes and nodes[-1].text.rstrip().endswith(b";"):
            pos = block.end_byte-1
            out.append(Site("before",pos,pos,"<end of block>",lexical_env(block,pos,params),posts,
                            19 if block==body else 10,brief(nodes[-1])))
    shapes = records(target,{s.shape.split("<")[0] for s in out if s.shape})
    for s in out:
        s.fields = shapes.get(s.shape.split("<")[0],{})
    return sorted(out,key=lambda s:-s.rank)


def evidence(search,site):
    seeds = " ".join([site.syntax,site.previous,*site.goals])
    symbols = logic.words(seeds)
    if "@" in seeds:
        symbols.add("view")
    supplied = logic.words(" ".join(txt(n) for n in j.clauses(search.target,"requires")))
    ranked = []
    for d in search.cat.decls:
        if d.library or d is search.target or d.mode not in ("proof","spec"):
            continue
        path = search.cat.call_owner(d,search.target)
        if not path:
            continue
        posts = [txt(n) for n in j.clauses(d,"ensures")]
        premises = " ".join(txt(n) for n in j.clauses(d,"requires"))
        observations = set(re.findall(r"\b(\w+)\s*\(|\b([A-Z][A-Z_0-9]+)\b"," ".join(posts)))
        shared = {a or b for a,b in observations} & symbols
        usable = set(re.findall(r"\b(\w+)\s*\(",premises)) & supplied
        score = 4*len(shared) + 9*(d.name in symbols) + 2*len(usable) + (d.name in supplied)
        if score:
            ranked.append((-score,d.mode!="proof",path,d,posts))
    result = []
    for _,_,path,d,posts in sorted(ranked,key=lambda r:r[:3]):
        header = path+"("+", ".join(k+": "+v for k,v in d.params.items())+")"
        if d.mode=="spec" and (block:=arg(d.node,"body")) is not None and len(block.text)<500:
            header += " = "+txt(block)
        else:
            header += " "+ " ".join(f"{k} {txt(n)}" for k in ("requires","ensures")
                                     for n in j.clauses(d,k) if len(n.text)<=360)
        if len(header)<=850:
            result.append((path,d,header))
    proof = next((e for e in result if e[1].mode=="proof"),None)
    return [proof,*[e for e in result if e!=proof][:3]] if proof else result[:4]


def local_goals(site):
    # Preserve a complete field specification even when an aggregate has many postconditions.
    if site.kind=="value" and site.fields:
        constrained = [g for g in site.goals if logic.words(g) & site.fields.keys()]
        if constrained:
            return constrained
    symbols = logic.words(site.syntax+" "+site.previous)
    return sorted(site.goals,key=lambda g:-len(logic.words(g)&symbols))


def card(search,site,decls):
    goals = local_goals(site)
    req = [txt(n) for n in j.clauses(search.target,"requires")]
    seeds = logic.words(" ".join([site.syntax,*goals[:2]]))
    req.sort(key=lambda q:-len(seeds&logic.words(q)))
    def budget(items,count,limit):
        out = []
        for x in items:
            if len(out)<count and len(x)<=limit:
                out.append(x)
                limit-=len(x)
        return out
    task = {"value":"Give the initializer expression at this binding.",
            "before":"Supply local proof statements immediately before this statement.",
            "forall":"Supply the steps inside the quantified proof. The program introduces its binders and guard."}[site.kind]
    info = dict(operation=task,variables=site.scope,statement=site.syntax,preceding=site.previous,
                goals=budget(goals, max(4,len(site.fields)),1600),
                assumptions=budget(req,3,800),repository=[e[2] for e in decls])
    if site.fields:
        info["constructor"] = {site.shape:site.fields}
    return ("Verus local proof search. Return JSON {\"alternatives\":[\"...\",\"...\"]}. Each string is one "
            "candidate for the indicated operation. For a call argument you can write ?variable to enumerate "
            "in-scope values of the same type as variable. At most two ordered proof steps per alternative. "
            "Use only valid Verus and existing definitions.\n"+json.dumps(info,ensure_ascii=False))


def static(search,site,decls):
    if site.kind=="value":
        mapping = {}
        returns = txt(arg(search.target.node,"return_type"))
        name = re.match(r"\(\s*(\w+)\s*:",returns)
        for raw in site.goals if name else ():
            n=logic.fs.node(raw)
            if not n or txt(arg(n,"operator")) not in ("==","=~=","==="):
                continue
            left,right = arg(n,"left"),arg(n,"right")
            for a,b in ((left,right),(right,left)):
                if a.type=="field_expression" and txt(arg(a,"value")).strip() in (name[1],name[1]+"@"):
                    mapping[txt(arg(a,"field"))]=txt(b)
                elif txt(a) in (name[1],name[1]+"@") and not site.fields:
                    yield txt(b)
        if site.fields and site.fields.keys()<=mapping.keys():
            yield site.shape.split("<")[0]+" { "+", ".join(k+": "+mapping[k] for k in site.fields)+" }"
        yield from (v for v,t in site.scope.items() if t and t==site.shape)
        return
    if site.kind=="forall":
        yield ""
    for path,d,_ in decls:
        if d.mode!="proof":
            continue
        names = list(d.params)
        domains = [[v for v,t in site.scope.items() if t==typ] for typ in d.params.values()]
        for vals in islice(product(*domains),3):
            yield j.ct.induction.branch.call_text(d.name if "self" in names else path,d.params,dict(zip(names,vals)))


def proposals(reply,site):
    raw = reply.strip()
    if raw.startswith("```"):
        raw = re.sub(r"^```(?:json)?\s*|\s*```$","",raw)
    try:
        data = json.loads(raw)
    except ValueError:
        return
    items = data.get("alternatives") if isinstance(data,dict) else None
    for plan in items[:4] if isinstance(items,list) else ():
        if not isinstance(plan,str) or len(plan)>1400:
            continue
        names = unique(re.findall(r"\?(\w+)",plan))
        if any(not site.scope.get(n) for n in names):
            continue
        domains = [[n,*[v for v,t in site.scope.items() if v!=n and t==site.scope[n]]] for n in names]
        for values in islice(product(*domains),12):
            env = dict(zip(names,values))
            yield re.sub(r"\?(\w+)",lambda m:env[m[1]],plan)


def digest(raw):
    return sha256(raw).hexdigest()


def edit(site,payload):
    return dict(kind=site.kind,start=site.start,end=site.end,head=site.head,payload=payload)


def materialize(search,edits,choices):
    source = search.raw
    lookup = {s.key:s for s in choices}
    inserts = {}
    previous_end = -1
    for item in sorted(edits,key=lambda x:(x["start"],x["end"])):
        key = (item["kind"],item["start"],item["end"],item["head"])
        if key not in lookup or item["start"]<previous_end:
            return None
        s = lookup[key]
        value = item["payload"].strip()
        if logic.TRUST.search(value) or re.search(r"\b(?:proof_from_false|uninterp|axiom|fn|ensures|requires|decreases_when)\b|#\s*!?\[\s*(?:cfg|verifier)",value):
            return None
        if s.kind=="value":
            if not logic.expression(value):
                return None
            text = value
        else:
            if logic.clean_stmts(value) is None or (not value and s.kind=="before"):
                return None
            text = "\n"+(s.head if s.kind=="forall" else "proof {")+"\n"+value+"\n}\n"
        inserts.setdefault((s.start,s.end),[]).append(text.encode())
        previous_end = s.end
    for (lo,hi),parts in reversed(inserts.items()):
        source = source[:lo]+b"".join(parts)+source[hi:]
    return source.decode()
