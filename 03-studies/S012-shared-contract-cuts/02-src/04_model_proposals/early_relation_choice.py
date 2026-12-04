"""Choose a source fact, source-owned edit site and contract clause before looking up proof rules."""
from dataclasses import dataclass, replace
import json
import re

import anchored_proof_edits as local


def one_line(text):
    return " ".join(text.split())


def features(text):
    return local.logic.words(text)-{"let","self","mut","ghost","tracked","int","nat","old","as","is","true","false"}


@dataclass
class Edge:
    site: object
    source: str
    goal: str
    score: tuple


def visible_sources(search,site):
    earlier = [(one_line(local.txt(n)),0) for n in local.j.clauses(search.target,"requires")]
    block = local.arg(search.target.node,"body")
    enclosing = [n for n in local.walk(block) if n.type=="block" and n.start_byte<site.start<n.end_byte]
    for b in enclosing:
        for stmt in b.named_children:
            if stmt.end_byte>site.start or stmt.type in local.SKIP:
                continue
            raw = local.brief(stmt)
            if raw and not any(n.type=="block" for n in local.walk(stmt)):
                earlier.append((one_line(raw),1))
        parent=b.parent
        if parent and parent.type=="if_expression" and local.arg(parent,"consequence")==b:
            earlier.append((one_line(local.txt(local.arg(parent,"condition"))),1))
    return [(q,d) for q,d in earlier if 0<len(q)<=220]


def menu(search,sites):
    buckets = []
    for site in sites:
        action = one_line(site.syntax)
        if len(action)>220 or not action:
            continue
        sources = visible_sources(search,site)
        if not sources:
            sources = [("entry parameters: "+", ".join(search.target.params),0)]
        goals = [one_line(g) for g in site.goals if len(one_line(g))<=260]
        found = []
        for goal in goals:
            for source,locality in sources:
                if source==goal:
                    continue
                overlap = len(features(source)&features(goal))
                context = len(features(action)&features(goal))+len(features(action)&features(source))
                score = (site.kind=="value" and site.rank>=90,overlap>0,overlap+context,locality,site.rank)
                found.append(Edge(site,source,goal,score))
        if found:
            found.sort(key=lambda e:e.score,reverse=True)
            first = found[0]
            other = next((e for e in found[1:] if e.goal!=first.goal),None)
            buckets.append([first,other] if other else [first])
    buckets.sort(key=lambda b:b[0].score,reverse=True)
    # Cover distinct sites before spending additional slots on the same goal.
    result,seen = [],set()
    for turn in range(2):
        for group in buckets:
            if len(group)<=turn:
                continue
            e = group[turn]
            key = (e.site.syntax,e.site.kind,e.source,e.goal)
            if key not in seen:
                result.append(e)
                seen.add(key)
            if len(result)==6:
                return result
    return result


def prompt(edges,free):
    rows = []
    for i,e in enumerate(edges):
        rows.append(dict(id=i,source=e.source,at=one_line(e.site.syntax),
                         operation="initializer" if e.site.kind=="value" else "proof before statement",
                         need=e.goal))
    choice = "Select one row" if free else "Use row 0 (fixed by the program)"
    return (choice+" for the most useful local proof. Before seeing any lemmas, give one short Verus "
            "intermediate boolean expression that follows at this site and helps its need; for an initializer "
            "give the value expression instead. Return JSON only: {\"id\":0,\"relation\":\"expression\"}. "
            "Rows are alternatives, not facts about one another.\n"+json.dumps(rows,ensure_ascii=False))


def decision(reply,edges,free):
    raw = re.sub(r"^```(?:json)?\s*|\s*```$","",reply.strip())
    try:
        v=json.loads(raw)
    except ValueError:
        return None
    if not isinstance(v,dict):
        return None
    k,expr=v.get("id"),v.get("relation")
    if type(k) is not int or not 0<=k<len(edges) or (not free and k!=0):
        return None
    if not isinstance(expr,str) or len(expr)>620 or not local.logic.expression(expr):
        return None
    return k,expr.strip()


def downstream(search,edge,relation):
    focus = replace(edge.site,goals=(relation,edge.goal),previous=edge.source)
    decls = local.evidence(search,focus)
    context = json.loads(local.card(search,focus,decls).split("\n",1)[1])
    context.pop("goals")
    context["proposed_relation"] = relation
    context["required"] = edge.goal
    return ("Complete this one local Verus edit using the proposed relation and repository contracts. "
            "Return JSON {\"alternatives\":[\"...\"]}, at most three alternatives. Each must be one "
            "initializer expression or up to two ordered proof steps as the operation requests. "
            "A call argument ?variable asks the engine to enumerate values of its type.\n"+
            json.dumps(context,ensure_ascii=False)),decls
