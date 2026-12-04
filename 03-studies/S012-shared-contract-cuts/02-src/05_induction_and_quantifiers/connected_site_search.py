"""Continue a partial Verus proof from the best native-checked loop candidate."""
from copy import copy
from itertools import islice
import json
import re
import time

import connected_proof_sites as local
import connected_site_edits as edits
import control_flow_card
import dependency_request
import diagnostic_subsets
import statement_slices
import call_premise_card
import witness_transport
import range_prefix
import observation_inference
import local_proof_actions
import premise_alignment
import write_effect_alignment
import goal_decomposition
from loop_contract_search import Search, a, native


class FrontierSearch(Search):
    def __init__(self,*args):
        super().__init__(*args)
        self.frontier=None

    def verify(self,src,trace=False):
        result=super().verify(src,trace)
        issues=result["issues"]
        missing=any("loop must have a decreases clause" in x["message"] for x in issues)
        if (result["count"] or missing) and issues and not result["timeout"]:
            rank=(not missing,-len(issues),src!=self.s.original)
            if self.frontier is None or rank>self.frontier[0]:
                self.frontier=(rank,src,result)
        return result


def continue_search(first, ask, *, strategy="range_prefix", subset_search=diagnostic_subsets.search):
    """Use the same native checker, accepted-source replay, and outer wall clock."""
    split_post = strategy == "goal_decomposition"
    align = strategy == "premise_alignment" or split_post
    use_actions = strategy == "local_actions" or align
    extended = strategy == "observation_inference" or use_actions
    use_prefix = strategy == "range_prefix" or extended
    premise_search = use_prefix or strategy in ("call_premise", "producer_join", "witness_transport")
    if not premise_search and strategy not in ("fixed", "dependency", "diagnostic_subsets", "control_flow", "statement_slices"):
        raise ValueError("unknown local search strategy")
    select_dependency = strategy in ("dependency", "diagnostic_subsets")
    show_path = premise_search or strategy in ("control_flow", "statement_slices")
    rec=dict(stage="none",checks=[],requests=[],accepted=None)
    if first.rec["accepted"] or first.frontier is None:
        return rec
    _,base,verdict=first.frontier
    view=copy(first.s)
    if base!=view.original:
        view.raw,view.original=base.encode(),base
        view.cat=first.panel.sc.Catalog.from_extracted(view.raw,first.panel.RELEASE/"vstd")
        view.target=first.panel.sc.ext.target_of(view.cat,first.row)
        if view.target is None:
            return rec
    def left():
        return 300-(time.monotonic()-first.started+first.debit)
    if left()<2:
        return rec
    task=local.task(view,verdict)
    if show_path:
        task=control_flow_card.task(view,verdict,task)
    if task is None and premise_search:
        task=dependency_request.seed_task(view,verdict)
    if task is None and select_dependency:
        task=dependency_request.seed_task(view,verdict)
    space = witness_transport.Space(view) if (use_prefix or strategy=="witness_transport") and witness_transport.tail(view.target) is not None else None
    prefix = next(range_prefix.plans(view), None) if use_prefix else None
    if task is None and (extended or prefix or (space and space.options)):
        task=local.Task([],None,"")
    if not task:
        return rec
    rec.update(stage="opened",frontier=a.digest(base.encode()),sites=[s.kind for s in task.sites],
               header=bool(task.header),prompt_chars=len(task.prompt))
    seen=set(first.seen)
    def check(src,kinds,feedback=None):
        if not src or src in (base,first.s.original) or left()<1 or len(rec["checks"])>=8:
            return False
        digest=a.digest(src.encode())
        if digest in seen:
            return False
        seen.add(digest)
        if feedback is None:
            test=first.panel.compact(first.s.original,src,min(12,left()))
        else:
            bounds = (1, src.count("\n") + 1)
            detail = native.verify(first.panel,first.s.original,src,view.target.name,bounds,min(12,left()))
            feedback.update(issues=detail["issues"],count=detail["count"],accepted=False)
            test=dict(accepted=detail["accepted"],verifier_accepted=detail["native"],checker_accepted=detail["accepted"])
        rec["checks"].append(dict(hash=digest,edits=kinds,native=test["verifier_accepted"],safe=test["checker_accepted"]))
        if test["accepted"] and left()>=1:
            second=first.panel.compact(first.s.original,src,min(12,left()))
            if second["accepted"] and left()>=0:
                from difflib import unified_diff
                rec["accepted"]=dict(hash=digest,edits=kinds,replay=second,patch="".join(unified_diff(
                    first.s.original.splitlines(True),src.splitlines(True),"input.rs","proved.rs")))
        return bool(rec["accepted"])
    # Let the program first try one type-correct local instantiation at each site.
    program_sites = list(enumerate(task.sites))
    if show_path:
        points = local.issue_points(view,verdict["issues"])
        program_sites.sort(key=lambda item: (
            min((abs(item[1].start-pos) for pos,_,primary in points if primary),default=0),
            -item[1].rank))
    for i,site in program_sites:
        if show_path and len(rec["checks"])>=2:
            break
        decls=a.evidence(view,site)
        for value in islice(local.focus.candidates(view,site,decls),1):
            if check(local.focus.render(view,site,value),["program",str(i)]):
                rec["stage"]="program"
                return rec
    if left()<2:
        return rec
    def request(prompt,kind,cap):
        if not prompt or left()<2 or (extended and rec["requests"]):
            return ""
        answer,shared=ask(prompt,min(cap,left()-1))
        if shared:
            first.debit+=answer["seconds"]
        valid=answer.get("returned_model")==first.panel.MODEL and answer.get("status")=="completed"
        rec["requests"].append(dict(valid=valid,kind=kind,status=answer.get("status"),
            tokens=(answer.get("usage") or {}).get("total_tokens"),seconds=answer.get("seconds"),prompt=prompt))
        return answer.get("text","") if valid else ""
    if use_actions and local_proof_actions.run(view,verdict,check,rec):
        return rec
    if align and (write_effect_alignment.run(view,verdict,check,request,rec) or
                  premise_alignment.run(view,verdict,check,request,rec)):
        return rec
    if split_post and goal_decomposition.run(view,verdict,check,request,rec):
        return rec
    if extended and observation_inference.run(view,verdict,check,request,rec,generic_exit=not use_actions,grounded_cases=align):
        return rec
    if space and space.run(check,request,rec):
        return rec
    if prefix and range_prefix.run(view,prefix,check,request,rec):
        return rec
    if premise_search and call_premise_card.run(view,verdict,first,check,request,rec,trace=strategy=="producer_join"):
        return rec
    selected_task=False
    if select_dependency:
        menu=dependency_request.Menu(view,verdict,task)
        opts=menu.options
        chosen=0 if len(opts)==1 else None
        if len(opts)>1:
            reply=request(menu.selection_prompt(),"dependency",60)
            try:
                data=json.loads(re.sub(r"^\x60\x60\x60(?:json)?\s*|\s*\x60\x60\x60$","",reply.strip()))
                idx=data.get("read") if isinstance(data,dict) else None
                if type(idx) is int and 0<=idx<len(opts):
                    chosen=idx
            except ValueError:
                pass
        rec["dependency"]=dict(options=len(opts),selected=chosen,expanded=False)
        if chosen is not None:
            selected=menu.expand(opts[chosen])
            if selected:
                old_keys={s.key for s in task.sites}
                rec["dependency"].update(kind=opts[chosen].kind,expanded=True,sites=len(selected.sites),
                    additional_sites=sum(s.key not in old_keys for s in selected.sites),prompt_chars=len(selected.prompt))
                task=selected
                selected_task=True
                for i,source in islice(menu.program_edits(opts[chosen],task),2):
                    if check(source,["program","selected_contract",str(i)]):
                        rec["stage"]="selected_contract"
                        return rec
    reply=request(task.prompt,"proof",150)
    if reply and left()>1:
        if strategy=="diagnostic_subsets" or show_path:
            feedback_by_hash = dict(first.seen)
            feedback_by_hash[a.digest(base.encode())] = verdict
            def probe(src, labels):
                key = a.digest(src.encode())
                if key in feedback_by_hash:
                    return {"accepted": False, "issues": feedback_by_hash[key]["issues"]}
                detail = {}
                if check(src,labels,detail):
                    detail["accepted"] = True
                    rec["stage"] = "model"
                if detail:
                    feedback_by_hash[key] = detail
                return detail
            def active():
                return left()>1 and len(rec["checks"])<8
            if (premise_search or strategy=="statement_slices") and statement_slices.try_claims(view,task,reply,probe,active):
                return rec
            subset_search(view,task,reply,first.s,probe,active)
            return rec
        candidates=(edits.dependency_candidates(view,task,reply,first.s) if selected_task
                    else edits.candidates(view,task,reply))
        for kinds,src in candidates:
            if check(src,kinds):
                rec["stage"]="model"
                break
    return rec
