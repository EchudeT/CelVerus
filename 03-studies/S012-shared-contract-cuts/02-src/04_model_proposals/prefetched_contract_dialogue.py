"""Compress dialogue evidence using contract matching, grounded premises and the current verifier goal."""
import re

import contract_repair_dialogue as dialogue
import shared_relation_search as shared
import premise_join


def fit(records, limit):
    chosen=[]
    for record in records:
        if record and record not in chosen and len(record)+2<=limit:
            chosen.append(record)
            limit-=len(record)+2
    return chosen


class Task(dialogue.Task):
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

    def prompt(self,body,measure,diagnostics,reads,history):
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

    def resolve(self,queries,diag):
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
