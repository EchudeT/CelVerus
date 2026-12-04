"""Build one call-site subproblem and reuse the proved prefix for its remaining obligation."""
from dataclasses import asdict
import json

import call_premises as cp
import call_premise_rules as rules
import connected_proof_sites as local
import connected_site_edits as edits
import control_flow_card as flow
import loop_exit_requirements as exits
import statement_slices
import producer_join

a,pre = cp.a,cp.pre


def ranked(items,words,limit):
    ordered = sorted(items,key=lambda s:(-len(words & a.logic.words(s)),len(s)))
    return flow.bounded(ordered,limit)


def anchor(search, need):
    for site in a.sites(search):
        if site.kind=="before" and site.start==need.statement.start_byte:
            return site
    if search.target.mode=="proof":
        pos=need.statement.start_byte
        return a.Site("proof",pos,pos,cp.txt(need.statement),pre.scope_at(search,need.statement),(need.actual,),0)
    return None


class Context:
    def __init__(self, search, need, site):
        self.search,self.need,self.site = search,need,site
        self.header = pre.loops.analyze(search,[],selected=need.loop) if need.loop is not None else None
        self.entry = [cp.txt(n) for n in a.j.clauses(search.target,"requires")]
        self.path = cp.control_facts(need.call)
        self.words = a.logic.words(need.actual+" "+cp.txt(need.call))
        self.rules = rules.options(search,need,[*self.entry,*self.path])
        self.task = local.Task([site],self.header,"")
        self.exit_claim = ""
        self.frame = []
        self.provenance = None
        self.extra_calls = []
        if self.header:
            # Candidates at the loop head are independently checked for initiation and preservation.
            facts = cp.control_facts(need.loop)
            self.frame = list(dict.fromkeys([f for f in [self.header.bound,*ranked(facts,self.words,500)]
                                            if f and a.logic.expression(f)]))

    def program(self):
        if self.frame:
            yield edits.render(self.search,self.task,[("header",("",self.frame))])
        for rule in self.rules:
            if rule.call:
                yield local.focus.render(self.search,self.site,rule.call)
        if self.provenance and self.provenance.paths and all(not e["slots"] for e in self.provenance.paths):
            calls = producer_join.assemble(self.provenance.paths, [{} for _ in self.provenance.paths])
            yield local.focus.render(self.search, self.site, calls)
        if self.provenance and self.provenance.facts and not self.provenance.paths:
            facts = producer_join.useful_facts(self.provenance, self.need.actual)
            proof = "\n".join("assert("+f+");" for f in [*facts, self.need.actual])
            yield local.focus.render(self.search, self.site, proof)

    def trace_operands(self):
        ev = producer_join.evidence(self.search, self.need)
        generated = producer_join.candidates(self.search, self.need, ev, [*self.entry, *self.path])
        prior = {r.call for r in self.rules if r.call}
        self.extra_calls = [r for r in generated if r.call not in prior]
        if not self.extra_calls and (prior or not (ev.facts or ev.goals)):
            return
        if self.extra_calls:
            self.rules = [*self.extra_calls, *self.rules][:3]
        self.provenance = ev

    def move_to_exit(self, detail):
        if not self.header:
            return
        goals=exits.normal_exit(self.search,self.header,pre.scope_at(self.search,self.header.loop))
        sites=a.sites(self.search)
        for issue in detail["issues"]:
            spans=issue["spans"]
            exit_span=next((p for p in spans if p.get("label")=="at this exit" and
                            p["file_name"].replace("\\","/").endswith("candidate.rs")),None)
            post=next((p for p in spans if p.get("label")=="failed this postcondition" and
                       p["file_name"].replace("\\","/").endswith("candidate.rs")),None)
            if not exit_span or not post or exit_span["byte_start"]<self.header.loop.end_byte:
                continue
            site=next((s for s in sites if s.kind=="before" and s.start==exit_span["byte_start"]),None)
            raw=self.search.raw[post["byte_start"]:post["byte_end"]].decode()
            goal=next((g for g in goals if "".join(g.postcondition.split())=="".join(raw.split())),None)
            if site is None or goal is None:
                continue
            self.task.sites.append(site)
            term=a.logic.fs.node(goal.at_exit)
            if term is not None and cp.txt(cp.arg(term,"operator"))=="==":
                left,right=cp.arg(term,"left"),cp.arg(term,"right")
                if cp.txt(left)=="true":
                    term=pre.loops.phase.unwrap(right)
                elif cp.txt(right)=="true":
                    term=pre.loops.phase.unwrap(left)
            if term is not None and cp.txt(cp.arg(term,"operator"))=="==":
                left,right=cp.txt(cp.arg(term,"left")),cp.txt(cp.arg(term,"right"))
                # Extensional equality is a verifier-checked candidate for observed values.
                if "@" in left+right:
                    self.exit_claim="assert(("+left+") =~= ("+right+"));"
            return

    def card(self, remaining, already):
        need,s=self.need,self.search
        graph=cp.deps.Definitions(s.target)
        bindings=[]
        for name in sorted(self.words & self.site.scope.keys()):
            bindings.extend(cp.deps.local_text(d.node) for d in graph.slice(name,need.call))
        # Remain explicit about the state at which each fact is available.
        info=dict(call=cp.txt(need.call),required_here=need.actual,
                  entry=ranked(self.entry,self.words,650),path=ranked(self.path,self.words,430),
                  bindings=flow.bounded(bindings,550))
        if self.rules:
            info["rules"]={str(i):{k:v for k,v in asdict(rule).items() if v} for i,rule in enumerate(self.rules)}
        posts = [cp.txt(n) for n in a.j.clauses(s.target,"ensures")]
        if self.header:
            h=self.header
            scope=pre.scope_at(s,h.loop)
            bodies=cp.arg(h.loop,"body")
            returns=[dict(under=cp.control_facts(n),value=cp.txt(n)) for n in pre.loops.own_nodes(bodies)
                     if n.type=="return_expression"]
            current=[cp.txt(n) for c in pre.loops.loop_clauses(h.loop,"invariant")
                     for n in c.named_children if n.type not in a.SKIP]
            info["loop"]=dict(guard=h.guard,updates=h.updates,early_returns=returns[:3],
                              at_normal_exit=flow.bounded((g.at_exit for g in exits.normal_exit(s,h,scope)),530),
                              current_invariants=flow.bounded(current,520))
        info["caller_ensures"]=ranked(posts,self.words,620)
        if self.provenance:
            ev = self.provenance
            if ev.facts:
                info["producer_guarantees"] = producer_join.useful_facts(ev, need.actual)
            if ev.goals:
                info["projected_requirement"] = ev.goals[-1]
            if ev.paths:
                info["transition_path"] = [{**{k:step[k] for k in ("call","bind","slots","to")},
                    "constraints":[p for p in step["requires"] if a.logic.words(p) & step["slots"].keys()][:4]}
                    for step in ev.paths]
        if already:
            info["native_remaining"]=remaining
        if len(self.task.sites)>1:
            info["S1"]={"before":self.task.sites[1].syntax,"purpose":"prove the remaining postcondition at this exit"}
        prompt=('Supply the missing local Verus proof at this call. Entry facts refer to function entry. '
                'Return JSON with optional "S0" (proof statements just before the call), "rule" '
                '(ID of a grounded call to insert), "invariants" (Boolean facts at the enclosing loop head), '
                'and "S1" (proof statements at the exit if shown). '
                'When the call premise is now clear, connect the carried fact to the remaining exit.\n')
        if self.provenance and self.provenance.paths:
            prompt += ('The transition_path binds the state operand. Supply "arguments" as one object per '
                       'step with an expression for each remaining slot. The program assembles the calls.\n')
        return prompt+json.dumps(info,ensure_ascii=False)

    def candidates(self,reply):
        try:
            body = json.loads(reply.strip().removeprefix("```json").removesuffix("```").strip())
        except ValueError:
            return
        if not isinstance(body,dict):
            return
        if self.provenance and self.provenance.paths:
            proof = producer_join.assemble(self.provenance.paths, body.get("arguments"))
            if proof:
                src = local.focus.render(self.search, self.site, proof)
                if src:
                    yield ["producer_path"], src
                support = body.get("S0")
                if isinstance(support,str) and support.strip():
                    src = local.focus.render(self.search, self.site, support+"\n"+proof)
                    if src:
                        yield ["producer_path", "support"], src
        step=body.get("S0","")
        if not isinstance(step,str):
            return
        rule=str(body.get("rule",""))
        if rule in {str(i) for i in range(len(self.rules))}:
            step += "\n"+self.rules[int(rule)].call
        slots={"S0":step}
        if len(self.task.sites)>1 and isinstance(body.get("S1"),str):
            slots["S1"]=body["S1"]
        answer=json.dumps(dict(sites=slots,invariants=body.get("invariants",[])))
        if self.exit_claim:
            enriched=json.dumps(dict(sites={**slots,"S1":slots.get("S1","")+"\n"+self.exit_claim},
                                     invariants=body.get("invariants",[])))
            src=edits.render(self.search,self.task,edits.pieces(enriched,self.task),persistent_ghost=True)
            if src:
                yield ["exit", "joint"],src
        yield from edits.dependency_candidates(self.search,self.task,answer)
        for payload in statement_slices.slices(step):
            src=statement_slices.compile_slice(self.search,self.site,payload)
            if src:
                yield ["slice"],src


def signature(issue):
    def highlight(span):
        return " ".join(" ".join(line["text"][line["highlight_start"]-1:line["highlight_end"]-1]
                                  for line in span["text"]).split())
    primary=next((highlight(p) for p in issue["spans"] if p["is_primary"]), "")
    clause=next((highlight(p) for p in issue["spans"] if p.get("label")=="failed precondition"), "")
    return issue["message"],primary,clause


def context(view,demands,trace=False):
    chosen = None
    best = None
    for need in demands:
        site=anchor(view,need)
        if site:
            ctx = Context(view, need, site)
            if not trace:
                return ctx
            if chosen is None and any(r.call for r in ctx.rules):
                return ctx
            ctx.trace_operands()
            ev = ctx.provenance
            score = (bool(ctx.extra_calls), bool(ev and ev.paths), any(r.call for r in ctx.rules),
                     bool(ev and ev.facts), bool(ev and ev.goals))
            if best is None or score > best:
                chosen, best = ctx, score
    return chosen


def run(view,verdict,first,check,request,rec,*,trace=False):
    demands=cp.resolve(view,verdict)
    ctx=context(view,demands,trace)
    if ctx is None:
        return False
    identities={signature(i) for i in verdict["issues"] if i["message"]=="precondition not satisfied"}
    meta=rec["call_premise"]=dict(calls=len(demands),distinct=len({d.key for d in demands}),
                                    grounded_rules=sum(bool(o.call) for o in ctx.rules),retained=False)
    if trace:
        ev = ctx.provenance
        meta["provenance"] = dict(origins=ev.origins if ev else 0, facts=len(ev.facts) if ev else 0,
                                  projected=len(ev.goals) if ev else 0, edges=len(ev.paths) if ev else 0,
                                  new_grounded=len(ctx.extra_calls), call_offset=ctx.need.call.start_byte)
    best=None
    total=len(rec["checks"])
    for src in ctx.program():
        if len(rec["checks"])-total>=2:
            break
        feedback={}
        if check(src,["program","call_premise"],feedback):
            rec["stage"]="program"
            return True
        if not feedback.get("count"):
            continue
        current={signature(i) for i in feedback["issues"]}
        removed=identities-current
        # Do not promote a prefix that introduces a fresh invalid assertion or invariant.
        if removed and not any("assertion failed" in k[0] or "invariant not satisfied" in k[0]
                               for k in current-{signature(i) for i in verdict["issues"]}):
            rank=(len(removed),-len(current))
            if best is None or rank>best[0]:
                best=(rank,src,feedback)
    remaining=[]
    if best:
        from copy import copy
        _,src,detail=best
        updated=copy(view)
        updated.original,updated.raw=src,src.encode()
        updated.cat=first.panel.sc.Catalog.from_extracted(updated.raw,first.panel.RELEASE/"vstd")
        updated.target=first.panel.sc.ext.target_of(updated.cat,first.row)
        if updated.target:
            next_ctx=context(updated,cp.resolve(updated,detail),trace)
            if next_ctx is None and ctx.header:
                # Re-anchor an already satisfied loop access by its ordinal in the target.
                previous=[n for n in a.walk(cp.arg(view.target.node,"body")) if n.type==ctx.need.call.type
                          and cp.txt(n)==cp.txt(ctx.need.call)]
                matches=[n for n in a.walk(cp.arg(updated.target.node,"body")) if n.type==ctx.need.call.type
                         and cp.txt(n)==cp.txt(ctx.need.call)]
                if len(previous)==len(matches):
                    call=matches[previous.index(ctx.need.call)]
                    chain=list(cp.deps.enclosing(call))
                    stmt=next(n for n in chain if n.parent and n.parent.type=="block")
                    loop=next((n for n in chain if n.type in pre.loops.LOOPS),None)
                    next_ctx=context(updated,[cp.Demand(call,ctx.need.actual,ctx.need.formal,stmt,loop)],trace)
            if next_ctx:
                ctx=next_ctx
                remaining=flow.reported(updated,detail["issues"])
                meta["retained"]=True
                meta["fewer_original_reports"]=best[0][0]
                ctx.move_to_exit(detail)
    prompt=ctx.card(remaining,meta["retained"])
    rec["prompt_chars"]=len(prompt)
    reply=request(prompt,"call_premise",150)
    for labels,src in ctx.candidates(reply):
        if len(rec["checks"])>=8:
            break
        if check(src,["call_premise",*labels]):
            rec["stage"]="model"
            break
    return True
