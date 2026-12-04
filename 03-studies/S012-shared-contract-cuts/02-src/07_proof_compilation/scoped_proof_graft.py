"""Join fragments by lexical ownership and abstract opaque source words for native solvers."""
from dataclasses import dataclass
import re
from itertools import chain

import word_path_compiler as word


rel,p=word.rel,word.p
HOLE=rel.lexical.HOLE
PREFIX=b"verus! { proof fn test() {\n"
SUFFIX=b"\n} }"


def abstract_words(search,relations):
    consts=word.common.constants(search)
    if not consts:
        return
    aliases=word.alias_table(consts)
    identifiers=re.compile(r"\b(?:"+"|".join(map(re.escape,consts))+r")\b")
    bindings={}
    cache={}
    def expand(name,seen):
        if name in cache:
            return cache[name]
        if name in seen or len(seen)>14:
            raise word.OutsideFragment()
        n=consts[name]
        rhs=next((p.arg(q,"value") for q in n.named_children if q.type=="const_assign_or_spec"),None)
        attrs=n.parent.text[:n.start_byte-n.parent.start_byte] if n.parent.type=="declaration_with_attrs" else b""
        if name in aliases:
            value=expand(aliases[name],seen|{name}) if aliases[name] in consts else aliases[name]
        elif rhs is None or b"external_body" in attrs or b"opaque" in attrs:
            local="solver_word_"+str(len(bindings))
            if local in search.original:
                raise word.OutsideFragment()
            bindings[name]=local
            value=local
        else:
            value="("+identifiers.sub(lambda m:expand(m[0],seen|{name}),rhs.text.decode())+")"
        cache[name]=value
        return value
    for plan in chain(word.compile_paths(search,relations),word.compile_projections(search,relations),
                      word.common.word_projections(search,relations)):
        bindings.clear()
        cache.clear()
        try:
            body=identifiers.sub(lambda m:expand(m[0],set()),plan.body)
        except word.OutsideFragment:
            continue
        if not bindings or len(body)>220000:
            continue
        # All abstract variables are equal to their source constants in the surrounding proof.
        prefix=["let "+local+" = "+name+";" for name,local in bindings.items()]
        yield rel.Plan("\n".join([*prefix,body]),plan.measure,plan.helper)


def identifiers(n):
    return {q.text.decode() for q in p.rep.walk(n) if q.type in ("identifier","self")}


def binders(n):
    if n.type=="let_declaration":
        pat=p.arg(n,"pattern")
        return identifiers(pat) if pat else set()
    if n.type in ("closure_parameters","parameters"):
        return {p.arg(q,"pattern").text.decode() for q in n.named_children if p.arg(q,"pattern") is not None}
    return set()


def parse_plan(plan):
    raw=PREFIX+plan.body.encode()+SUFFIX
    t=rel.lexical.tree(raw)
    outer=next((q for q in p.rep.walk(t) if q.type=="function_item"),None)
    return raw,p.arg(outer,"body") if outer else None


def scope_at(block,position):
    result=set()
    current=block
    while current is not None and current.type!="function_item":
        if current.type=="block":
            for stmt in current.named_children:
                if stmt.end_byte>position:
                    break
                if stmt.type=="declaration_with_attrs" and stmt.named_children:
                    stmt=stmt.named_children[-1]
                result.update(binders(stmt))
        elif current.type in ("assert_forall_expression","closure_expression","quantifier_expression"):
            expr=current.named_children[0] if current.type=="assert_forall_expression" else current
            for node in expr.named_children:
                result.update(binders(node))
        current=current.parent
    return result


@dataclass
class Script:
    plan:object
    source:bytes
    root:object
    locals:set
    uses:set


def script(plan):
    src,root=parse_plan(plan)
    if root is None:
        return None
    local=set().union(*(binders(q) for q in p.rep.walk(root)))
    return Script(plan,src,root,local,identifiers(root)-local)


def graft(host,part):
    """The fragment can only capture host locals if the insertion site actually binds them."""
    required=part.uses & host.locals
    if not required or (host.plan.helper and part.plan.helper and host.plan.helper!=part.plan.helper):
        return
    options=[]
    for block in (n for n in p.rep.walk(host.root) if n.type=="block"):
        active=[s for s in word.children(block) if s.type!="block_comment"]
        ranges=[(block.start_byte+1,block.end_byte-1,1),(block.end_byte-1,block.end_byte-1,0)]
        for stmt in active:
            overlap=len(rel.symbols(stmt.text.decode())&rel.symbols(part.plan.body))
            if overlap:
                ranges.append((stmt.start_byte,stmt.end_byte,2+min(6,overlap)))
        for child in block.named_children:
            if child.text==HOLE.encode():
                ranges.append((child.start_byte,child.end_byte,12))
        for start,end,rank in ranges:
            if required<=scope_at(block,start):
                options.append((-rank,block.end_byte-block.start_byte,start,end))
    for _,_,start,end in sorted(set(options))[:8]:
        body=(host.source[len(PREFIX):start]+b"\n"+part.plan.body.encode()+b"\n"+host.source[end:-len(SUFFIX)]).decode()
        yield rel.Plan(body,host.plan.measure or part.plan.measure,host.plan.helper or part.plan.helper)
