"""Partially evaluate source spec definitions into checked, path-guarded word lemmas."""
from dataclasses import dataclass
import re

import relation_elaboration as common

rel,j,p=common.rel,common.j,common.p


class OutsideFragment(ValueError):
    pass


@dataclass
class Constructed:
    fields:dict


def children(node):
    return [n for n in node.named_children if n.type not in ("line_comment","block_comment","attribute_item")]


def alias_table(constants):
    aliases={}
    for name,node in constants.items():
        clause=next((c for c in p.rep.walk(node) if c.type=="ensures_clause"),None)
        for prop in children(clause) if clause else ():
            eq=p.binary(prop,"==")
            if eq and eq[0].text.decode()==name and eq[1].type=="identifier":
                aliases[name]=eq[1].text.decode()
    return aliases


class Lower:
    def __init__(self,search,relations):
        self.search=search
        self.decls=common.definition_closure(search,relations)
        self.alias=alias_table(common.constants(search))
        self.lets=[]
        self.used=set()
        self.visits=0
        self.call_limit=9

    def text(self,value):
        if not isinstance(value,str) or len(value)>7000:
            raise OutsideFragment()
        return value

    def control(self,node,env,seen):
        node=p.unwrap(node)
        if node.type=="expression_statement" and len(children(node))==1 and not node.text.rstrip().endswith(b";"):
            return children(node)[0],env,seen
        if node.type=="block":
            ns=children(node)
            env=dict(env)
            if not ns:
                raise OutsideFragment()
            for let in ns[:-1]:
                if let.type=="declaration_with_attrs":
                    let=children(let)[-1]
                if let.type!="let_declaration" or p.arg(let,"pattern").type!="identifier":
                    raise OutsideFragment()
                rhs=self.term(p.arg(let,"value"),env,seen)
                if isinstance(rhs,Constructed):
                    env[p.arg(let,"pattern").text.decode()]=rhs
                else:
                    name="path_word_"+str(len(self.lets))
                    if name in self.search.original:
                        raise OutsideFragment()
                    self.lets.append((name,self.text(rhs)))
                    env[p.arg(let,"pattern").text.decode()]=name
            return ns[-1],env,seen
        if node.type=="call_expression":
            fn=p.arg(node,"function")
            argnodes=list(p.arg(node,"arguments").named_children)
            method=fn.type=="field_expression"
            name=(p.arg(fn,"field") if method else fn).text.decode().split("::")[-1]
            if method:
                argnodes.insert(0,p.arg(fn,"value"))
            ds=[d for d in self.decls if d.name==name and ("self" in d.params)==method and len(d.params)==len(argnodes)]
            if len(ds)==1 and name not in seen and len(seen)<self.call_limit:
                d=ds[0]
                args=[self.term(n,env,seen) for n in argnodes]
                block=p.arg(d.node,"body")
                if block is not None:
                    self.used.add(common.path(d,self.search.target))
                    return block,dict(zip(d.params,args)),(*seen,name)
        return None

    def term(self,node,env,seen=()):
        self.visits+=1
        if self.visits>4000:
            raise OutsideFragment()
        node=p.unwrap(node)
        kind=node.type
        txt=node.text.decode()
        if kind in ("identifier","self"):
            return env.get(txt,self.alias.get(txt,txt))
        if kind in ("integer_literal","boolean_literal","true","false"):
            return txt
        head=self.control(node,env,seen)
        if head:
            return self.term(*head)
        if kind=="struct_expression":
            fields={}
            for fld in children(p.arg(node,"body")):
                key=p.arg(fld,"field")
                value=p.arg(fld,"value")
                if key is None or value is None:
                    raise OutsideFragment()
                fields[key.text.decode()]=self.term(value,env,seen)
            return Constructed(fields)
        if kind=="field_expression":
            value=self.term(p.arg(node,"value"),env,seen)
            key=p.arg(node,"field").text.decode()
            if isinstance(value,Constructed) and key in value.fields:
                return value.fields[key]
            return "("+self.text(value)+")."+key
        if kind=="view_expression":
            return self.term(p.arg(node,"value"),env,seen)
        if kind=="type_cast_expression":
            ty=p.arg(node,"type").text.decode()
            value=self.text(self.term(p.arg(node,"value"),env,seen))
            if ty in ("nat","int"):
                return value
            return "("+value+" as "+ty+")"
        if kind=="binary_expression":
            op=p.arg(node,"operator").text.decode()
            l=self.text(self.term(p.arg(node,"left"),env,seen))
            r=self.text(self.term(p.arg(node,"right"),env,seen))
            return "("+l+" "+op+" "+r+")"
        if kind=="unary_expression":
            return "("+node.children[0].text.decode()+self.text(self.term(children(node)[-1],env,seen))+")"
        if kind=="if_expression":
            alt=p.arg(node,"alternative")
            if alt is None:
                raise OutsideFragment()
            v=[self.text(self.term(c,env,seen)) for c in (p.arg(node,"condition"),p.arg(node,"consequence"),children(alt)[-1])]
            return "(if "+v[0]+" { "+v[1]+" } else { "+v[2]+" })"
        if kind=="call_expression" and p.arg(node,"function").text==b"Ghost":
            return self.term(children(p.arg(node,"arguments"))[0],env,seen)
        if kind=="macro_invocation":
            if any(v in env for v in rel.words(txt)):
                raise OutsideFragment()
            return txt
        raise OutsideFragment()

    def paths(self,node,env=None,seen=(),guards=()):
        env={} if env is None else env
        node=p.unwrap(node)
        head=self.control(node,env,seen)
        if head:
            yield from self.paths(*head,guards)
        elif node.type=="if_expression":
            cond=self.text(self.term(p.arg(node,"condition"),env,seen))
            yield from self.paths(p.arg(node,"consequence"),env,seen,(*guards,cond))
            alt=p.arg(node,"alternative")
            if alt is not None:
                yield from self.paths(children(alt)[-1],env,seen,(*guards,"!("+cond+")"))
        elif node.type=="big_and_expression":
            for child in children(node):
                yield from self.paths(child,env,seen,guards)
        elif sides:=p.binary(node,"==>"):
            cond=self.text(self.term(sides[0],env,seen))
            yield from self.paths(sides[1],env,seen,(*guards,cond))
        elif sides:=p.binary(node,"&&"):
            for side in sides:
                yield from self.paths(side,env,seen,guards)
        elif node.type=="call_expression" and p.arg(node,"function").text==b"arbitrary":
            return
        else:
            yield guards,self.text(self.term(node,env,seen))


def imp(guards,body):
    return "(("+" && ".join("("+x+")" for x in guards)+") ==> ("+body+"))" if guards else body


def compile_paths(search,relations):
    low=Lower(search,relations)
    decltext=" ".join(d.node.text.decode() for d in low.decls)
    if not re.search(r"(?<!&)&(?!&)|<<|>>|\^",decltext):
        return
    try:
        goals=[item for prop in p.clause(search.target.node,"ensures") for item in low.paths(prop)]
    except OutsideFragment:
        return
    if not goals or len(goals)>72:
        return
    ctx=[]
    for pre in p.clause(search.target.node,"requires"):
        try:
            ctx.extend(imp(*item) for item in low.paths(pre))
        except OutsideFragment:
            continue
    lets=["let "+name+" = "+rhs+";" for name,rhs in low.lets]
    symbols=rel.words(" ".join([*lets,*ctx,*(v for guards,x in goals for v in (*guards,x))]))
    constants=common.constants(search)
    laws=[]
    for d in search.cat.decls:
        if d.library or d.params or d.node.type!="function_signature_item" or not re.search(rb"\b(?:proof|axiom)\s+fn\b",d.node.text[:100]):
            continue
        if p.clause(d.node,"requires") or d.module!=search.target.module:
            continue
        for q in p.clause(d.node,"ensures"):
            txt=q.text.decode()
            if len(txt)<150 and rel.words(txt)&constants.keys()&symbols:
                laws.append((d.name+"();",txt))
    ctx+=list(dict.fromkeys(v for _,v in laws))
    links=["assert("+x+");" for x in ctx]
    reveals=["reveal("+v+");" for v in sorted(low.used)]
    prelude=[*(v for v,_ in laws),*reveals,*lets,*links]
    for inline in (True,False):
        bindings=[f"({name} == {rhs})" for name,rhs in low.lets] if inline else []
        lemmas=[common.prove(leaf,"bit_vector",[*ctx,*bindings,*guard]) for guard,leaf in goals]
        if sum(map(len,lemmas))<=180000:
            yield rel.Plan("\n".join(dict.fromkeys([*prelude,*lemmas])))


def compile_projections(search,relations):
    aliases=alias_table(common.constants(search))
    if not aliases:
        return
    regex=re.compile(r"\b(?:"+"|".join(map(re.escape,aliases))+r")\b")
    for plan in common.word_projections(search,relations):
        used=sorted(set(regex.findall(plan.body)))
        if used:
            # Verify that the public spec aliases do describe the values used by the caller.
            bindings=["assert("+name+" == "+aliases[name]+");" for name in used]
            yield rel.Plan("\n".join([*bindings,regex.sub(lambda m:aliases[m[0]],plan.body)]))
