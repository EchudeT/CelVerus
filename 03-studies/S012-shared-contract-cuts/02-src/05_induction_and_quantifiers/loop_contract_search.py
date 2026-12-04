"""Run native loop-contract search with an optional call-precondition projection stage."""
from copy import copy
from dataclasses import asdict
from difflib import SequenceMatcher, unified_diff
import json
import re
import time

import loop_call_preconditions as pre
import loop_exit_card
import loop_exit_requirements
import loop_obligations as engine
import loop_relation_card as cards
import loop_vc_checks as native

a=engine.syntax


def messages(v):
    return [(i["message"], sorted({j for z in i["spans"] if z["is_primary"] for j in
             range(z["line_start"],z["line_end"]+1) if z["file_name"].replace("\\","/").endswith("candidate.rs")}))
            for i in v["issues"]]


def mapped_messages(v, original, candidate):
    m={}
    for i,j,n in SequenceMatcher(None,original.splitlines(),candidate.splitlines(),autojunk=False).get_matching_blocks():
        m.update((j+k+1,i+k+1) for k in range(n))
    return [(name,[m[k] for k in lines if k in m]) for name,lines in messages(v)]


def formula_answer(reply):
    try:
        v=json.loads(re.sub(r"^\x60\x60\x60(?:json)?\s*|\s*\x60\x60\x60$","",reply.strip()))
    except ValueError:
        return None
    return v.get("formula") if isinstance(v,dict) and isinstance(v.get("formula"),str) else None


class Search:
    def __init__(self, panel, search, row, ask, started, budget):
        self.panel,self.s,self.row,self.ask=panel,search,row,ask
        self.started,self.budget=started,budget
        self.debit=0.
        self.seen={}
        self.rec=dict(input=row["sha256"],route="base",checks=[],model=None,needs=[],accepted=None)

    def left(self):
        return self.budget-(time.monotonic()-self.started+self.debit)

    def verify(self,src,trace=False):
        s=self.s
        # Header edits preserve the original function start and shift only its end.
        bounds=(s.target.node.start_point[0]+1,s.target.node.end_point[0]+1+src.count("\n")-s.original.count("\n"))
        return native.verify(self.panel,s.original,src,s.target.name,bounds,min(12,max(.1,self.left())),trace)

    def check(self,src,stage,formulas=(),trace=False):
        if src is None or src==self.s.original:
            return None
        key=a.digest(src.encode())
        if key in self.seen:
            return self.seen[key]
        if len(self.seen)>=8 or self.left()<1:
            return None
        v=self.verify(src,trace)
        self.seen[key]=v
        self.rec["checks"].append(dict(stage=stage,hash=key,formulas=formulas,local=v["local"] if trace else None,
                                       errors=[m for m,_ in messages(v)],timeout=v["timeout"],native=v["native"]))
        if v["accepted"] and self.left()>=1:
            replay=self.panel.compact(self.s.original,src,min(12,self.left()))
            if replay["accepted"] and self.left()>=0:
                diff=unified_diff(self.s.original.splitlines(True),src.splitlines(True),"input.rs","proved.rs")
                self.rec["accepted"]=dict(stage=stage,hash=key,patch="".join(diff),replay=replay)
        return v

    def request(self,prompt,kind):
        if not prompt or self.left()<2:
            return ""
        answer,shared=self.ask(prompt,min(40,self.left()-1))
        if shared:
            self.debit+=answer["seconds"]
        valid=answer.get("status")=="completed" and answer.get("returned_model")==self.panel.MODEL
        usage=answer.get("usage") or {}
        self.rec["model"]=dict(kind=kind,chars=len(prompt),shared=shared,valid=valid,status=answer.get("status"),
                               tokens=usage.get("total_tokens"),prompt=prompt)
        return answer.get("text","") if valid and self.left()>0 else ""

    def legacy(self,h,missing,best,src):
        old=self.s
        kind="decreases measure" if missing and not h.measure else "invariant"
        prompt=engine.ask(old,h,kind,mapped_messages(best,old.original,src))
        result=formula_answer(self.request(prompt,kind))
        if not result:
            return
        measure="" if h.existing_measure else h.measure
        options=[(result,())] if kind=="decreases measure" else [(measure,(result,))]
        if kind=="invariant" and h.bound:
            options.append((measure,(h.bound,result)))
        for m,fs in options:
            self.check(engine.materialize(old,h,m,fs),"old_model",fs)
            if self.rec["accepted"]:
                break

    def search(self, use_calls, use_exit=False):
        s=self.s
        initial=self.verify(s.original)
        self.rec["initial"]=[m for m,_ in messages(initial)]
        if initial["accepted"]:
            return "bare"
        missing=any("loop must have a decreases clause" in m for m in self.rec["initial"])
        if not initial["count"] and not missing:
            return "input_or_timeout"
        h=engine.analyze(s,messages(initial))
        if h is None:
            return "no_header"
        best,base=initial,s.original
        best_count=None
        for measure,formulas in engine.proposals(s,h):
            src=engine.materialize(s,h,measure,formulas)
            v=self.check(src,"base_program",formulas)
            if self.rec["accepted"]:
                return "program"
            if v and v["count"] and (best_count is None or v["count"]<best_count):
                best,base,best_count=v,src,v["count"]
        if use_calls and self.left()>2:
            view=copy(s)
            if base!=s.original:
                view.raw,view.original=base.encode(),base
                view.cat=self.panel.sc.Catalog.from_extracted(view.raw,self.panel.RELEASE/"vstd")
                view.target=self.panel.sc.ext.target_of(view.cat,self.row)
            if view.target is not None:
                # Keep the same loop across the byte shift from the program header edits.
                num=engine.loops(s.target).index(h.loop)
                chosen=engine.loops(view.target)[num]
                header=engine.analyze(view,[("",[chosen.start_point[0]+1])])
                if header and header.loop==chosen:
                    needs,scope=pre.pull(view,header,best["issues"])
                    self.rec["needs"]=[asdict(n) for n in needs]
                    if use_exit and (not missing or header.existing_measure):
                        goals=loop_exit_requirements.normal_exit(view,header,scope)
                        self.rec["exit_goals"]=[asdict(g) for g in goals]
                        if goals:
                            outcome=self.exit_search(view,header,goals,needs,scope)
                            if outcome is not None:
                                return outcome
                    if needs:
                        return self.relations(view,header,needs,scope)
        self.rec["route"]="fallback" if use_calls else "old"
        self.legacy(h,missing,best,base)
        return "model" if self.rec["accepted"] else "unresolved"

    def relations(self,s,h,needs,scope):
        self.rec["route"]="call_preconditions"
        choice=None
        for need in needs[:2]:
            frame=cards.supporting_facts(s,h,need)
            meaning=cards.definition_fact(s,need,scope)
            if meaning:
                frame=list(dict.fromkeys([meaning["of"],meaning["clause"],*frame]))[:4]
            for part in [[need.header],list(dict.fromkeys([*frame,need.header]))]:
                src=engine.materialize(s,h,formulas=part)
                v=self.check(src,"projected_program",part,True)
                if self.rec["accepted"]:
                    return "program"
                if not v or not isinstance(v["count"],int):
                    continue
                status=v["local"]
                solved=status["entry"]==status["step"]=="proved"
                # Prefer an outstanding induction check with a concrete second-state expression.
                if solved:
                    raw=src.encode()
                    still_reported=any(raw[z["byte_start"]:z["byte_end"]].decode()==need.call
                                       for issue in v["issues"] if issue["message"]=="precondition not satisfied"
                                       for z in issue["spans"] if z["is_primary"] and z["file_name"].endswith("candidate.rs"))
                    if not still_reported:
                        continue
                rank=(not solved, status["entry"]=="proved", bool(need.next_requirement),
                      -v["count"],-len(part))
                if choice is None or rank>choice[0]:
                    choice=(rank,need,part,status,meaning)
        if choice is None:
            return "no_residual"
        _,need,part,status,meaning=choice
        prompt,terms=cards.build(s,h,need,scope,status,meaning)
        self.rec["selected"]=dict(formula=need.header,local=status,operands=terms)
        reply=self.request(prompt,"relation")
        if not reply:
            return "unresolved"
        for formula in cards.instantiate(reply,terms,prompt):
            for fs in (list(dict.fromkeys([*part,formula])),[formula]):
                self.check(engine.materialize(s,h,formulas=fs),"relation_model",fs)
                if self.rec["accepted"]:
                    return "model"
                if len(self.seen)>=8 or self.left()<1:
                    return "unresolved"
        return "unresolved"

    def exit_search(self,view,header,goals,needs,scope):
        goal,need=loop_exit_card.select(goals,needs,scope)
        prompt,terms=loop_exit_card.build(view,header,goal,need,scope)
        self.rec["exit_selected"]=dict(post=goal.postcondition,call=need.header if need else None)
        choices=[]
        existing={pre.txt(n) for clause in engine.loop_clauses(header.loop,"invariant")
                  for n in clause.named_children if n.type not in a.SKIP}
        support=[f for f in (header.bound,*loop_exit_requirements.frame(view,header,goal,scope),
                             need.header if need else "") if f and f not in existing]
        for formula in dict.fromkeys(f for f in (goal.progress,goal.guarded) if f):
            options=[(formula,)]
            if support:
                options.append(tuple(dict.fromkeys((formula,*support))))
            for fs in options:
                check=self.check(engine.materialize(view,header,formulas=fs),"exit_program",fs)
                if self.rec["accepted"]:
                    self.rec["route"]="exit"
                    return "program"
                if check and isinstance(check["count"],int):
                    choices.append((check["count"],fs))
        if not prompt or self.left()<2 or len(self.seen)>=8:
            return None
        self.rec["route"]="exit"
        reply=self.request(prompt,"exit_relation")
        bases=min(choices,key=lambda item:item[0])[1] if choices else ()
        for relation in cards.instantiate(reply,terms,prompt):
            for fs in ((relation,),tuple(dict.fromkeys((*bases,relation)))):
                self.check(engine.materialize(view,header,formulas=fs),"exit_model",fs)
                if self.rec["accepted"]:
                    return "model"
                if len(self.seen)>=8 or self.left()<1:
                    return "unresolved"
        return "unresolved"

    def run(self,use_calls=True,use_exit=False):
        outcome=self.search(use_calls,use_exit)
        elapsed=time.monotonic()-self.started
        self.rec.update(outcome="deadline" if self.left()<0 and self.rec["accepted"] is None else outcome,
                        wall_seconds=round(elapsed,3),seconds=round(elapsed+self.debit,3))
        return self.rec
