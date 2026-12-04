"""Construct proof skeletons from the masked crate, then complete a checked frontier."""
from time import monotonic
from types import SimpleNamespace

from backward_premise import Consumers, plans as consumer_plans
from boundaries import claims, patches
from clause_coverage import j, join, probe as coverage_probe, programs
from common import MODEL, write
from consumer_branch import branch, input_guard
from contract_recurrence import transitions
from induction_frames import frames
from induction_residual import Branches, Task, base_candidates, fragments, open_goals, residual_prompt
from interval_closure import plans as intervals
from native_code_solver import complete
from repository_derivation_trial import menus
from solver_assertions import assertions


def block(statements):
    return "{\n"+"\n".join(statements)+"\n}"


def minimize(stmts, check):
    width=(len(stmts)+1)//2
    while width:
        i=0
        while i<len(stmts):
            subset=stmts[:i]+stmts[i+width:]
            if subset and check(block(subset))["verified"]:
                stmts=subset
            else:
                i+=width
        width//=2
    return block(stmts)


def solve(repo, d, raw, probe, submit, meter, deadline, home):
    cat=repo.catalog
    node=d.node.child_by_field_name("body")
    lo,hi=node.start_byte,node.end_byte
    first_line=1+raw[:lo].count(b"\n")
    local_cache={}
    full_cache={}
    sketches=[]
    turns=[]
    def local(body):
        if body not in local_cache:
            local_cache[body]=probe(raw[:lo]+body.encode()+raw[hi:])
        return local_cache[body]

    def full(body):
        if body not in full_cache:
            full_cache[body]=submit(body.encode())
        return full_cache[body]

    def record(stage,seed):
        (home/"seed.rs").write_bytes(seed.encode())
        write(home/"route.json",dict(stage=stage))

    def direct(stage,body):
        if local(body)["verified"] and full(body)["passed"]:
            record(stage,body)
            return True
        return False

    def diagnostics(res):
        return [e["message"]+" | "+" ".join(s for _,_,ss in e["spans"] for s in ss)[:300]
                for e in res["errors"]]

    if full("{}")["passed"]:
        record("empty","{}")
        return
    for depth in (1,4):
        for option in menus(repo,d,depth)[0][:3]:
            body=option["body"]
            if body in local_cache:
                continue
            if direct("contracts",body):
                return
            sketches.append((option,dict(errors=diagnostics(local(body)))))
    for plan in sorted(intervals(cat,d),key=lambda p:len(p.body)):
        if direct("interval",plan.body):
            return
    stmts=assertions(d)
    if stmts and local(block(stmts))["verified"]:
        if direct("decision",minimize(stmts,local)) or direct("decision",block(stmts)):
            return

    posts=[n for q in d.node.named_children for n in q.named_children if n.type=="ensures_clause"]
    preferred=None
    prefix=[]
    goals=list(dict.fromkeys(j.fs.text(n) for n in join.atoms(j.clauses(d,"ensures"))))
    if len(posts)==1 and goals and not d.result:
        chains=programs(repo,d,[dict(body=opt["body"],**res) for opt,res in sketches])
        if len(chains)>1:
            plan=dict(file=d.file,body_start=lo,body_end=hi,goals=goals,chains=chains,
                      ensures=(posts[0].start_byte,posts[0].end_byte))
            live,negative,log=coverage_probe(plan,probe,raw)
            if not live and log and not log[-1]["summary"]:
                for i,chain in enumerate(chains[1:],1):
                    if len(log)>=6:
                        break
                    hits,missing,records=coverage_probe(dict(plan,chains=[(),chain]),probe,raw,
                                                        max_checks=min(3,6-len(log)))
                    live.extend((i if h else 0,k) for h,k in hits)
                    negative=list(set(negative)|set(missing))
                    log.extend(records)
            ranked=[]
            for i,chain in enumerate(chains[1:],1):
                covered={k for h,k in live if h==i}
                gain=covered.intersection(negative)
                if gain:
                    ranked.append((len(gain),len(covered),-len(chain),-i))
            if ranked:
                prefix=list(chains[-max(ranked)[3]])
                body=block(prefix)
                if direct("coverage",body):
                    return
                preferred=("coverage",body,diagnostics(local(body)))
    frontier=[]
    for kind,code in frames(cat,d)[:5]:
        body=block([*prefix,code])
        if direct("induction_frame",body):
            return
        issues={e["message"] for e in local(body)["errors"]}
        if issues and issues<={"assertion failed","postcondition not satisfied","precondition not satisfied"}:
            frontier.append((("precondition not satisfied" in issues,kind!="recursion_and_binder"),body))
    if frontier:
        body=min(frontier,key=lambda x:x[0])[1]
        preferred=("induction_frame",body,diagnostics(local(body)))

    frame=None
    for program in list(dict.fromkeys(transitions(cat,d)))[:4]:
        body=block([program])
        if direct("recurrence",body):
            return
        if frame is None and {e["message"] for e in local(body)["errors"]}=={"postcondition not satisfied"}:
            frame=Branches.from_transition(program)
    view=SimpleNamespace(cat=cat,target=d,raw=cat.modules[d.file])

    def ask(dialog,prompt,previous):
        left=int(deadline-monotonic())
        if left<=1:
            return [],[]
        reply=meter.call(MODEL,[dict(role="user",content=prompt)],8000,"low",min(80,left))
        if reply["status"] not in ("completed","incomplete") or reply["returned_model"]!=MODEL:
            raise RuntimeError("Unexpected branch completion response")
        turns.append(dict(prompt=prompt,answer=reply["text"],usage=reply.get("usage")))
        write(home/"branch-dialogue.json",turns)
        return fragments(dialog,reply["text"],previous)

    if frame:
        goals=[j.fs.text(n) for n in j.clauses(d,"ensures")]
        fills={}
        def gaps():
            body,offsets=frame.render(fills,goals)
            return open_goals(local(body),offsets,d.file,first_line)
        remaining=gaps()
        if remaining.get("base"):
            for code in base_candidates(d,frame,cat):
                fills["base"]=code
                if direct("recurrence_base",frame.render(fills)[0]):
                    return
                observed=gaps()
                if observed and not observed["base"] and observed["step"]:
                    remaining=observed
                    break
                fills.pop("base")
        if sum(map(bool,remaining.values()))==1:
            side=next(s for s in remaining if remaining[s])
            seed=frame.render(fills)[0]
            record("recurrence_branch",seed)
            dialog=Task(view)
            previous=feedback=reads=""
            for _ in range(3):
                prompt=residual_prompt(dialog,frame,side,[goals[i] for i in remaining[side]],previous,feedback,reads)
                queries,options=ask(dialog,prompt,previous)
                reads="\n".join(dialog.index.lookup(q,1600,2) for q in queries[:2])
                for fragment in options:
                    fills[side]=fragment
                    candidate=frame.render(fills)[0]
                    if full(candidate)["passed"]:
                        return
                    previous=fragment
                    feedback="\n".join(full(candidate)["errors"][:3])

    for variant in consumer_plans(Consumers(cat),d):
        seed=block(variant["calls"])
        if direct("consumer",seed):
            return
        if len(posts)!=1:
            continue
        req=next((n for q in d.node.named_children for n in q.named_children if n.type=="requires_clause"),None)
        start=req.start_byte+len(b"requires") if req else posts[0].start_byte
        for guard in variant["gaps"][:2]:
            if not input_guard(guard,d):
                continue
            boundary=claims(guard,d)
            if not boundary:
                continue
            head=raw[:start]+((" " if req else "requires ")+guard+",\n").encode()+raw[start:lo]
            if not probe(head+seed.encode()+raw[hi:])["verified"] or probe(head+b"{}"+raw[hi:])["verified"]:
                continue
            if not any(probe(raw[:posts[0].start_byte]+("ensures "+claim+",\n").encode()
                             +raw[posts[0].end_byte:lo]+b"{}"+raw[hi:])["verified"] for claim in boundary):
                continue
            draft=branch(guard,seed,"")
            if direct("consumer_branch",draft):
                return
            record("consumer_complement",draft)
            dialog=Task(view)
            context=dialog.index.lookup(dialog.head+" "+guard,2800,4)
            feedback="\n".join(diagnostics(local(draft))[:3])
            previous=""
            for _ in range(2):
                prompt="\n\n".join(["Complete only the else branch in a body fence. You may request a named interface in a read fence.",
                                      dialog.owner,dialog.head,"In scope: !("+guard+")",context,feedback])
                queries,options=ask(dialog,prompt,previous)
                for q in queries[:2]:
                    feedback+="\n"+dialog.index.lookup(q,1800,3)
                for fragment in options:
                    candidate=branch(guard,seed,fragment)
                    result=full(candidate)
                    if result["passed"]:
                        return
                    if local(candidate)["verified"]:
                        blamed=set()
                        for e in result.get("details",[]):
                            for file,line,_ in e["spans"]:
                                file=file.replace("\\","/")
                                if file==d.file and line>first_line+candidate.count("\n"):
                                    line-=candidate.count("\n")-node.text.count(b"\n")
                                blamed.update(x for x in cat.rules if x is not d and not x.library and x.file==file
                                              and x.line<=line<=x.node.end_point.row+1)
                        for other in sorted(blamed,key=lambda x:(x.file,x.line)):
                            if any(full(b)["passed"] for b in dict.fromkeys(patches(candidate,other,d,cat))):
                                return
                    previous=fragment
                    feedback=fragment+"\n"+"\n".join(result["errors"][:3])
            break
        else:
            continue
        break
    from checked_sketch import usable_sketches
    stage="contracts"
    if preferred:
        stage,body,errors=preferred
        preferred_sketch=[(dict(body=body),dict(errors=errors))]
        if usable_sketches(preferred_sketch):
            sketches=preferred_sketch
        else:
            stage="contracts"
    _,rounds=complete(repo,d,sketches,full,model=MODEL,deadline=deadline,api_client=meter,
                      max_calls=max(0,11-len(turns)),prefer_checked=True,
                      record_seed=lambda seed:record(stage+"_completion",seed))
    write(home/"dialogue.json",rounds)
