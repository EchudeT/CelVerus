"""Compress dialogue evidence using contract matching, grounded premises and the current verifier goal."""
import re
import json

import contract_repair_dialogue as dialogue
import shared_relation_search as shared
import premise_join
import residual_obligation
import coupled_obligations


def fit(records, limit):
    chosen=[]
    for record in records:
        if record and record not in chosen and len(record)+2<=limit:
            chosen.append(record)
            limit-=len(record)+2
    return chosen


class Task(dialogue.Task):
    residual_policy = "submit"

    def __init__(self,view):
        super().__init__(view)
        self.entry=shared.interface(view,"requires")
        goals=shared.interface(view,"ensures")
        grounded=[]
        if view.target.mode=="proof" and not view.target.result:
            plans,_=premise_join.build(view.cat,view.target)
            for plan in plans[:4]:
                grounded.append("Within "+str(dict(plan.scope.bind))+" given "+str(plan.scope.guards)+
                                " to prove "+plan.scope.goal+" try "+" ".join(plan.calls)+"; still requires "+str(plan.needs))
        matched=shared.select_contracts(view,self.entry,goals,self.initial)
        self.matched=fit([*grounded,*matched],2100)
        self.catalog=self.index.catalog(self.base_query)[:1400].rsplit(", ",1)[0]
        self.initial_records=[]
        self.seen_records=[]
        self.read_only_turns = 0
        self.edit_next = False
        self.residual = None
        self.requested_names = []
        self.group = None
        self.grouped_bodies = set()
        self.last_submission = False

    def after_candidate(self, body, diagnostics):
        if self.residual_policy in ("revise","project"):
            self.residual = residual_obligation.project(self,body,diagnostics)

    def finalize(self, prompt):
        return prompt + ("\nFinal verifier submission. The declarations already retrieved and the current "
                         "body are available above. Return one body fence with the full updated target body "
                         "contents. Address the failing path and preserve executable statements verbatim. "
                         "Supply the strongest concrete candidate you can construct; the program runs Verus.")

    def parse(self, answer, body, current_measure):
        reads, choices = super().parse(answer,body,current_measure)
        step = dialogue.a.logic.sections(answer).get("step","").strip()
        if self.residual and step and len(step)<8000 and not dialogue.FORBIDDEN.search(step):
            for edited in residual_obligation.insert_step(body,step,self.residual["site"],scoped=self.residual_policy=="revise"):
                if not dialogue.FORBIDDEN.search(edited) and dialogue.a.logic.clean_stmts(edited) is not None:
                    choices.append((edited,current_measure))
        return reads,list(dict.fromkeys(choices))

    def observe_reads(self, queries, checked, previous, current):
        """Switch actions when repeated reads have not produced a checkable edit."""
        if checked:
            self.read_only_turns = 0
            self.edit_next = False
        elif queries:
            self.read_only_turns += 1
            repeated = bool(previous) and set(current.split("\n\n")) <= set(previous.split("\n\n"))
            self.edit_next = self.edit_next or repeated or self.read_only_turns >= 4
        else:
            self.read_only_turns = 0

    def edit_prompt(self, body, measure, diagnostics, reads, history):
        if self.residual_policy=="group":
            self.group=coupled_obligations.select(self,body)
            if self.group:
                packet=json.dumps(self.group,ensure_ascii=False)
                interfaces=self.index.lookup(packet,3600,5)
                return "\n\n".join(filter(None,[
                    "Write one coordinated Verus edit for this group. Use the branch and the call's "
                    "entry/exit states to establish the related target clauses, or prove the listed "
                    "premises together before applying the rule. old in a callee contract is relative "
                    "to that call. Supply concrete code in a body fence (body contents) or an edits "
                    'fence with {"edits":[{"old":"literal text","new":"replacement"}]}. '
                    "Keep all executable statements and the declared contract.",
                    self.owner,self.head,"Inherited clauses "+str(self.extra),"Current body\n"+body,
                    "Current decreases "+measure if measure else "", "Obligation group\n"+packet,
                    "Related interfaces\n"+interfaces, "Verifier\n"+diagnostics[:900]]))
        lines = diagnostics.splitlines()
        start = next((i for i,line in enumerate(lines) if line.lstrip().startswith("error:")), 0)
        goal = "\n".join(lines[start:start+8])[:1450]
        evidence = fit([*self.matched,*self.initial_records,*reads.split("\n\n")], 7200)
        prompt = "\n\n".join(filter(None, [
            "Write one concrete proof step toward the verifier obligation below. A partial step is "
            "useful: the program can check it and show which premise remains. Use a body fence "
            "with the updated body contents, or an edits fence containing "
            '{"edits":[{"old":"literal body text","new":"complete replacement string"}]}. '
            "Keep executable statements intact. Use actual contracts or a local argument. "
            "Preserve the trust boundary. The program checks placements of repeated text.",
            self.owner, self.head, "Inherited clauses "+str(self.extra),
            "Current body\n"+body, "Decreases "+(measure or "(original)"),
            "Verifier obligation\n"+goal, "Available contracts\n"+"\n\n".join(evidence),history[-1600:]
        ]))
        if self.residual_policy=="slice" and not self.last_submission and body not in self.grouped_bodies:
            self.grouped_bodies.add(body)
            group=coupled_obligations.select(self,body)
            if group:
                self.group=coupled_obligations.extend(self,body,group)
                prompt += "\nSolve the linked obligations in one concrete edit. Callee old is relative to the call.\n"+json.dumps(self.group)
        return prompt

    def prompt(self,body,measure,diagnostics,reads,history):
        self.group=None
        if self.residual:
            r = self.residual
            query = r["goal"]+" "+" ".join(r["context"])
            evidence = self.index.lookup(query,3600,5)
            if self.residual_policy == "revise":
                return self.revision_prompt(body,measure,r,evidence)
            return "\n\n".join(filter(None,[
                "Continue the current Verus proof at the indicated site. Supply one missing proof step "
                "in a step fence. The program keeps the body, tries insertion locations and checks "
                "the complete function. For a change to existing code, use an edits fence with "
                '{"edits":[{"old":"literal text","new":"replacement"}]}. Keep executable behavior and contracts.',
                self.owner,self.head,"Inherited clauses "+str(self.extra),
                "Current body\n"+body, "Current decreases "+measure if measure else "",
                "Next obligation ("+r["mode"]+")\n"+r["goal"], r["site"],
                "Conditional contracts at this call site\n"+"\n".join(r["context"]) if r["context"] else "",
                "Candidate interfaces\n"+evidence]))
        if self.edit_next:
            return self.edit_prompt(body, measure, diagnostics, reads, history)
        if not self.initial_records:
            # The first-stage proof sketch is available before the strong model is called.
            names=set(re.findall(r"\b(\w+)\s*(?:::<[^>]*>)?\s*\(",history))
            hits=[e.path+"\n"+e.content for e in self.index.rows if not e.library and e.name in names
                  and "proof fn" in e.content]
            self.initial_records=fit([*self.matched,*sorted(hits,key=len),
                                      *self.start_evidence.split("\n\n")],4800)
        return "\n\n".join([dialogue.GUIDE,self.owner,self.head,"Inherited clauses "+str(self.extra),
                            "Current body\n"+body,"Decreases "+(measure or "(original)"),
                            "Verifier\n"+diagnostics,
                            "Contracts and grounded calls (E0, E1, ... refer to the target requires in source order)\n"+
                            "\n\n".join(self.initial_records),
                            "Other lemma names\n"+self.catalog,"Requested contracts\n"+reads,
                            history])

    def revision_prompt(self, body, measure, residual, evidence):
        # Reuse the model's earlier exact requests. Present a compact index of
        # the conclusions, so that a long shared requires list cannot hide a branch.
        options = []
        for name in dict.fromkeys(reversed(self.requested_names)):
            for decl in self.view.cat.byname.get(name,()):
                if decl.mode != "proof" or decl is self.decl:
                    continue
                goals = shared.a.j.clauses(decl,"ensures")
                signature = self.view.cat.call_owner(decl,self.decl) or decl.key
                contract = " ".join(" ".join(shared.a.txt(g).split()) for g in goals)
                options.append(signature+"("+", ".join(decl.params)+") conditionally ensures "+contract[:850])
        return "\n\n".join(filter(None,[
            "Complete the target using its current proof as a draft. Diagnose whether the failing "
            "obligation is provable under the branch conditions. If a previous proof step assumes too "
            "much, replace it or split the branch. You can chain several calls in one response. "
            "Use a body fence for the complete updated contents or edits for exact replacements "
            '({"edits":[{"old":"literal text","new":"replacement"}]}). Use a step fence for an insertion. '
            "Retain all executable statements, contract and trust boundary.",
            self.owner,self.head,"Inherited clauses "+str(self.extra),"Current body\n"+body,
            "Decreases "+measure if measure else "", "Obligation\n"+residual["goal"],residual["site"],
            "\n".join(residual["context"]), "Interfaces\n"+evidence,
            "Previously requested proof contracts (conclusions only)\n"+"\n".join(fit(options,4200)) if options else "",
            "Relevant definitions already retrieved\n"+"\n\n".join(fit(self.seen_records,2200)) if self.seen_records else ""]))

    def resolve(self,queries,diag):
        if self.residual_policy == "revise":
            for q in queries:
                self.requested_names.extend(re.findall(r"\b[A-Za-z_]\w*\b",q))
        fresh=[]
        for q in queries:
            # Prefer exact identifier hits and allow semantic/concept requests via retrieval.
            entries=self.index.lookup(q,4500,4).split("\n\n")
            fresh.extend(entries)
        if diag:
            fresh.extend(self.index.lookup(diag,1500,2).split("\n\n"))
        current=fit((v for v in [*fresh,*self.seen_records] if v not in self.initial_records),7200)
        self.seen_records=current
        return "\n\n".join(current)
