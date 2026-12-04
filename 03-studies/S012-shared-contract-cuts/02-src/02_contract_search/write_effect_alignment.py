"""Project an actual preceding write's contract onto a missing call premise."""
from dataclasses import dataclass
import re

import call_premises as cp
import diagnostic_subsets
import guarded_induction
import premise_alignment as align
import spec_projection

obs=align.obs
a,pre,arg,txt=cp.a,cp.pre,cp.arg,cp.txt


@dataclass
class Effect:
    statement: object
    call: str
    fact: str
    snapshot: str


def leaves(search,goal):
    node=a.logic.fs.node(goal)
    if node is None:
        return []
    parts=guarded_induction.conjuncts(node)
    result=[]
    for part in parts:
        expanded=spec_projection.instance(search,search.target,part) if part.type=="call_expression" else None
        if expanded:
            _,body,env=expanded
            for child in guarded_induction.conjuncts(body):
                try:
                    result.append(pre.substitute(child,env))
                except ValueError:
                    continue
        else:
            result.append(txt(part))
    return [v for v in obs.distinct(result) if obs.usable(v)][:12]


def target_roots(search,need):
    scope=pre.scope_at(search,need.call)
    return (set(search.target.params)|set(scope)) & a.logic.words(need.actual)


def effects(search,need):
    involved=target_roots(search,need)
    statements=need.statement.parent.named_children
    for stmt in reversed([s for s in statements if s.end_byte<=need.statement.start_byte]):
        n=pre.unwrap_stmt(stmt)
        pattern=None
        if n.type=="let_declaration":
            pattern=arg(n,"pattern")
            n=arg(n,"value")
        if n is None or n.type!="call_expression":
            continue
        name,actuals=pre.call_parts(n)
        is_method=arg(n,"function").type=="field_expression"
        declarations=[d for d in search.cat.byname.get(name,()) if not d.library and d.mode in ("exec","proof")
                      and len(d.params)==len(actuals) and ("self" in d.params)==is_method]
        scope=pre.scope_at(search,n)
        if len(declarations)>1 and is_method:
            ty=pre.binding_closure.TermTypes(search.cat,search.target).infer(txt(actuals[0]),scope) or ""
            owner=ty.lstrip("& ").removeprefix("mut ").strip().split("<")[0].split("::")[-1]
            declarations=[d for d in declarations if d.owner.split("<")[0].split("::")[-1]==owner]
        if len(declarations)!=1:
            continue
        d,=declarations
        params=[v for v in arg(d.node,"parameters").named_children if v.type in ("self_parameter","parameter")]
        if len(params)!=len(actuals):
            continue
        env={}
        writes={}
        for (formal,_),param,value in zip(d.params.items(),params,actuals):
            mutable=b"&mut" in b"".join(param.text.split())
            wrapped=re.fullmatch(r"(Tracked|Ghost)\((\w+)\)",formal)
            if wrapped:
                ctor,args=pre.call_parts(value)
                if ctor!=wrapped[1] or len(args)!=1:
                    break
                formal,value=wrapped[2],args[0]
            if not pre.IDENT.fullmatch(formal):
                break
            if value.type=="reference_expression":
                value=arg(value,"value")
            if value is None:
                break
            term=txt(value)
            env[formal]=term
            if mutable and involved & a.logic.words(term):
                writes[formal]=term
        else:
            if not writes:
                continue
            result=obs.origins.result_name(d)
            if result and pattern is not None and pre.IDENT.fullmatch(txt(pattern)):
                env[result]=txt(pattern)
            snapshot_name="proof_pre_state_"+str(stmt.start_point[0]+1)
            while re.search(r"\b"+snapshot_name+r"\b",search.original):
                snapshot_name+="_"
            for q in a.j.clauses(d,"ensures"):
                for clause in guarded_induction.conjuncts(q):
                    code=txt(clause)
                    if result and result not in env and result in a.logic.words(code):
                        continue
                    old=set(re.findall(r"\bold\(\s*(\w+)\s*\)",code))
                    if len(old)>1 or not old.issubset(writes):
                        continue
                    snapshot=""
                    if old:
                        formal=next(iter(old))
                        receiver=writes[formal]
                        ty=scope.get(receiver,"")
                        referent="*"+receiver if receiver=="self" or ty.lstrip().startswith("&") else receiver
                        snapshot="let ghost "+snapshot_name+" = "+referent+";"
                        code=re.sub(r"\bold\(\s*"+formal+r"\s*\)","(&"+snapshot_name+")",code)
                    if re.search(r"\bold\s*\(",code):
                        continue
                    try:
                        fact=pre.substitute(code,env)
                    except ValueError:
                        continue
                    if obs.usable(fact):
                        yield Effect(stmt,txt(n),fact,snapshot)


def proof(search,statements):
    body="\n".join("assert("+v+");" for v in statements)
    return "\n"+("proof {\n"+body+"\n}" if search.target.mode=="exec" else body)+"\n"


def edit(search,need,selected,goals):
    raw=search.raw
    insertions=[(need.statement.start_byte,proof(search,goals))]
    for effect in selected:
        insertions.append((effect.statement.end_byte,proof(search,[effect.fact])))
        if effect.snapshot:
            insertions.append((effect.statement.start_byte,"\n"+effect.snapshot+"\n"))
    for pos,text in sorted(insertions,key=lambda site:site[0],reverse=True):
        raw=raw[:pos]+text.encode()+raw[pos:]
    return raw.decode()


def observations(expr):
    node=a.logic.fs.node(expr)
    if node is None:
        return set()
    return {re.sub(r"[\s()]","",txt(n)) for n in a.walk(node)
            if n.type in ("call_expression","field_expression","index_expression")}


def localize(search,need,parts,check,trace):
    pos=need.statement.start_byte
    block=proof(search,parts).encode()
    src=(search.raw[:pos]+block+search.raw[pos:]).decode()
    feedback={}
    if check(src,["program","expand_call_premise"],feedback):
        return [],True
    spans=list(diagnostic_subsets.diagnostic_spans(feedback.get("issues",[])))
    wanted=[]
    for part in parts:
        statement=("assert("+part+");").encode()
        lo=pos+block.index(statement)
        if any(lo<=start<lo+len(statement) or lo<end<=lo+len(statement) for start,end in spans):
            wanted.append(part)
    trace.setdefault("cuts",[]).append(dict(checked=len(parts),open=len(wanted)))
    return wanted,False


def run(search,verdict,check,request,rec):
    for need in cp.resolve(search,verdict):
        candidates=list(effects(search,need))
        parts=leaves(search,need.actual)
        if not candidates or not parts:
            continue
        # Query the components together, and use only diagnostics inside the newly inserted assertions.
        trace=rec["alignment"]=dict(kind="state",writes=len({x.statement.start_byte for x in candidates}),
                                    effects=len(candidates),components=len(parts))
        wanted,complete=localize(search,need,parts,check,trace)
        if complete:
            rec["stage"]="program"
            return True
        children=obs.distinct(c for goal in wanted for c in leaves(search,goal) if c!=goal)
        if children:
            nested,complete=localize(search,need,children[:12],check,trace)
            if complete:
                rec["stage"]="program"
                return True
            if nested:
                wanted=nested
        trace["localized"]=len(wanted)
        if not wanted:
            continue
        roots=target_roots(search,need)
        profiles={e.fact:observations(e.fact) for e in candidates}
        choices=[]
        for goal in wanted:
            obs_goal=observations(goal)
            matched=[(len(obs_goal & profiles[e.fact]),len(a.logic.words(e.fact)&(a.logic.words(goal)-roots)),
                      e.statement.start_byte,-len(e.fact),e) for e in candidates]
            matched.sort(key=lambda v:v[:4],reverse=True)
            selected=[]
            covered=set()
            for exact,shared,_,_,e in matched:
                overlap=obs_goal & profiles[e.fact]
                if (not selected and (exact or shared)) or (overlap-covered and all(s.statement!=e.statement for s in selected)):
                    selected.append(e)
                    covered.update(overlap)
                if len(selected)==2:
                    break
            if selected:
                choices.append(((len(covered),matched[0][:2]),selected,goal))
        if not choices:
            continue
        _,selected,leaf=max(choices,key=lambda v:v[0])
        trace["selected"]=len(selected)
        if check(edit(search,need,selected,[leaf,need.actual]),["program","write_effect"]):
            rec["stage"]="program"
            return True
        info=dict(writes=[dict(call=e.call[:180],established=e.fact,before=e.snapshot) for e in
                          sorted(selected,key=lambda e:e.statement.start_byte)],
                  needed_before=txt(need.call)[:200],wanted=leaf)
        term=align.answer(request,info,"relation")
        trace["returned"]=bool(term)
        if term:
            for goals in ([term,leaf,need.actual],[term,leaf],[term]):
                if check(edit(search,need,selected,goals),["model","write_effect"]):
                    rec["stage"]="model"
                    break
        return True
    return False
