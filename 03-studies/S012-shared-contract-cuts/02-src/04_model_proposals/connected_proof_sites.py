"""Build a bounded proof task from a partial candidate and its native diagnostic spans."""
from dataclasses import dataclass, replace
import json

import loop_call_preconditions as pre
import loop_contract_search as loop_search
import loop_obligations as loops
import obligation_focus as focus

a = focus.edits


@dataclass
class Task:
    sites: list
    header: object
    prompt: str


def issue_points(search, issues):
    points = []
    for issue in issues:
        for span in issue["spans"]:
            offset = span["byte_start"]
            if not span["file_name"].replace("\\","/").endswith("candidate.rs"):
                continue
            if search.target.node.start_byte <= offset < search.target.node.end_byte:
                points.append((offset, issue["message"], span["is_primary"]))
    return points


def pick_sites(search, issues):
    choices = a.sites(search)
    points = issue_points(search,issues)
    if search.target.mode == "proof":
        site = focus.focus(search,loop_search.messages({"issues":issues}),choices)
        if site:
            choices.insert(0,site)
    if not choices:
        return []
    body = a.arg(search.target.node,"body")
    statements = {n.start_byte:n for n in a.walk(body) if n.parent is not None and n.parent.type=="block"}
    def score(site):
        node = statements.get(site.start)
        width = node.end_byte-node.start_byte if node is not None else 1
        hit = max((1+int(primary)+int("precondition" in msg)
                   for pos,msg,primary in points if site.start<=pos<site.start+width),default=0)
        ghost = site.kind=="value" and site.rank>=90
        return (ghost,hit, -width if hit else 0,site.rank,-site.start)
    choices.sort(key=score,reverse=True)
    first=choices[0]
    selected=[first]
    shared=a.logic.words(first.syntax+" "+" ".join(first.goals)) & first.scope.keys()
    for other in choices[1:]:
        if other.start==first.start or other.kind in ("forall","proof") or first.kind in ("forall","proof"):
            continue
        if shared & a.logic.words(other.syntax+" "+other.previous) and other.syntax!=first.syntax:
            selected.append(other)
            break
    return selected


def task(search, verdict):
    issues=verdict["issues"]
    sites=pick_sites(search,issues)
    if not sites:
        return None
    primary=sites[0]
    h=loops.analyze(search,[("",[focus.line_at(search,primary.start)])])
    if h and not h.loop.start_byte<=primary.start<=h.loop.end_byte:
        h=None
    needs=[]
    if h:
        needs,_=pre.pull(search,h,issues)
    local={}
    words=set()
    for i,site in enumerate(sites):
        goals=list(a.local_goals(site))
        # A resolved callee precondition belongs at the call, with actual arguments.
        exact=next((n for n in needs if n.call in site.syntax),None)
        if exact:
            goals.insert(0,exact.actual)
        goal=next((g for g in goals if len(g)<=540),"")
        relevant=a.logic.words(site.syntax+" "+site.previous+" "+goal)
        names=sorted(site.scope,key=lambda k:(k not in relevant,k))
        words.update(relevant)
        local["S"+str(i)]=dict(edit=site.kind,statement=site.syntax[:420],preceding=site.previous[:260],
            need=goal,operands={k:site.scope[k] for k in names[:10]})
        if site.head:
            local["S"+str(i)]["inside"]=site.head
    card=dict(sites=local)
    if h:
        existing=[a.txt(n) for c in loops.loop_clauses(h.loop,"invariant")
                  for n in c.named_children if n.type not in a.SKIP and len(n.text)<=280]
        card["loop"]=dict(guard=h.guard or h.loop.type,updates=[x for x in h.updates if len(x)<=180][:4],
                          has_measure=h.existing_measure,already=existing[:4])
        words.update(a.logic.words(h.guard+" "+" ".join(h.updates)))
    facts=[a.txt(n) for n in a.j.clauses(search.target,"requires") if len(n.text)<=330]
    card["entry"]=sorted(facts,key=lambda f:(-len(words&a.logic.words(f)),len(f)))[:3]
    card["reported"]=list(dict.fromkeys(i["message"] for i in issues))[:4]
    decls=a.evidence(search,primary)
    card["declarations"]=[v[2] for v in decls if len(v[2])<=480][:2]
    prompt=('Complete one local Verus proof. Return a JSON object with optional "sites" (map of S labels '
            'to local Verus statements, or an expression for a value edit). At a forall site write its proof body. '
            'If a loop is shown, "invariants" may list Boolean expressions holding across iterations; use '
            '"measure" only for a missing decreases. Connect an invariant to its use when both are needed. '
            'Use only in-scope variables. The verifier checks the combinations.\n')
    raw=json.dumps(card,ensure_ascii=False)
    if len(raw)>4950:
        card.pop("declarations")
        raw=json.dumps(card,ensure_ascii=False)
    return Task(sites,h,prompt+raw) if len(raw)<=4950 else None
