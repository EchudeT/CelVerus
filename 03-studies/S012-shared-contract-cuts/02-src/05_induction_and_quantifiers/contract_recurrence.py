"""Lift one-step equations in other public proof contracts to induction on the caller."""
from itertools import combinations

from induction_frames import call, ind, j, join, p


def equations(catalog, target):
    for lemma in catalog.decls:
        if (lemma is target or lemma.library or lemma.mode != "proof" or lemma.result or
                lemma.module != target.module or lemma.owner != target.owner or lemma.generics):
            continue
        for post in join.atoms(j.clauses(lemma, "ensures")):
            implication = p.binary(post, "==>")
            left_right = p.binary(implication[1] if implication else post, "==")
            if not left_right:
                continue
            left,right = map(ind.spec_application,left_right)
            if not left or not right or left[0] != right[0] or len(left[1]) != len(right[1]):
                continue
            formals = list(map(j.fs.text, left[1]))
            if set(formals) != set(lemma.params) or len(formals) != len(set(formals)):
                continue
            yield lemma, left[0], formals, right[1], implication[0] if implication else None


def transitions(catalog, target):
    if not j.clauses(target, "decreases"):
        return
    observations = {}
    for post in join.atoms(j.clauses(target,"ensures")):
        for term in j.subterms(post):
            app = ind.spec_application(term)
            if app:
                observations.setdefault(app[0],set()).add(tuple(map(j.fs.text, app[1])))
    for lemma,name,formals,updates,guard in equations(catalog,target):
        candidates = []
        for actual in sorted(observations.get(name,())):
            if len(actual) != len(formals):
                continue
            env = dict(zip(formals,actual))
            updated = {}
            for old,node in zip(actual,updates):
                value = j.fs.replace(node,env)
                if old != value:
                    if old not in target.params or old in updated and updated[old] != value:
                        break
                    updated[old] = value
            else:
                if updated:
                    guards = (j.fs.replace(guard,env),) if guard is not None else ()
                    candidates.append((updated, guards, call(lemma,env)))
        for width in range(min(len(candidates),2),0,-1):
            for group in combinations(candidates,width):
                assignments = {}
                guards = []
                helpers = []
                for update,conditions,helper in group:
                    if any(k in assignments and assignments[k] != v for k,v in update.items()):
                        break
                    assignments.update(update)
                    guards.extend(conditions)
                    helpers.append(helper)
                else:
                    body = "\n".join([*dict.fromkeys(helpers),call(target,{**{k:k for k in target.params},**assignments})])
                    guard = " && ".join("("+g+")" for g in dict.fromkeys(guards))
                    if guard:
                        yield "if "+guard+" {\n"+body+"\n}"
                    else:
                        yield body
