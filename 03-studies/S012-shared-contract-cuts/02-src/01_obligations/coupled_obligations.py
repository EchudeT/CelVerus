"""Group branch-local postconditions or sibling premises of a visible proof rule."""
from collections import deque
import re

import premise_join as join
from proof_dependencies import enclosing, guards
from residual_obligation import compact, syntax, statements, relations, composition
from loop_call_preconditions import call_parts, substitute


def clauses(decl, role):
    return syntax.clause(decl.node, role)


def target_atoms(target):
    """Split positive conjunctions only. Keep destructuring lets with their leaves."""
    for clause in clauses(target, "ensures"):
        node = clause
        while node.type == "parenthesized_expression" and len(node.named_children) == 1:
            node = node.named_children[0]
        bindings = []
        if node.type == "block" and node.named_children:
            preceding = node.named_children[:-1]
            if all(any(n.type == "let_declaration" for n in syntax.rep.walk(c)) for c in preceding):
                bindings = [compact(syntax.txt(c)) for c in preceding]
                node = node.named_children[-1]
        for atom in join.atoms([node]):
            yield atom, " ".join([*bindings, compact(syntax.txt(atom))])


def predicate_names(node):
    return {call_parts(n)[0] for n in syntax.rep.walk(node) if n.type == "call_expression"}


def branch_path(node):
    path = guards(node)
    for ancestor in enclosing(node):
        if ancestor.type == "match_arm":
            pattern = syntax.arg(ancestor,"pattern")
            match = next((n for n in enclosing(ancestor) if n.type=="match_expression"),None)
            if pattern is not None and match is not None:
                path.append(syntax.txt(syntax.arg(match,"value"))+" matches "+syntax.txt(pattern))
    return [compact(g) for g in path]


def branch_groups(task, body):
    goals = list(target_atoms(task.decl))
    for call in statements(body):
        path = branch_path(call)
        if not path:
            continue
        name, args = call_parts(call)
        choices = [d for d in task.view.cat.byname.get(name,()) if d is not task.decl
                   and not d.library and len(d.params)==len(args) and d.mode in ("exec","proof")]
        if len(choices)!=1:
            continue
        decl = choices[0]
        env = {}
        for k,v in zip(decl.params,args):
            unpack = re.fullmatch(r"(\w+)\((\w+)\)",k)
            if unpack:
                cons,inside=call_parts(v)
                if cons!=unpack[1] or len(inside)!=1:
                    break
                env[unpack[2]]=syntax.txt(inside[0])
            elif k!=syntax.txt(v):
                env[k]=syntax.txt(v)
        else:
            unpack=None
        if unpack:
            continue
        let = next((a for a in enclosing(call) if a.type in ("let_declaration","block")),None)
        result = next((c for c in decl.node.named_children if c.type=="named_return_type"),None)
        if let and let.type=="let_declaration" and syntax.arg(let,"value")==call and result:
            param = next((n for n in result.named_children if n.type=="identifier"),None)
            pattern = syntax.arg(let,"pattern")
            if param and pattern and pattern.type=="identifier":
                env[syntax.txt(param)] = syntax.txt(pattern)
        outputs = []
        for role in ("requires","ensures"):
            for q in clauses(decl,role):
                try:
                    formula = substitute(q,env)
                except ValueError:
                    continue
                if len(formula)<=750:
                    outputs.append((role,formula,predicate_names(q)))
        actual_roots = {syntax.txt(n) for arg in args for n in syntax.rep.walk(arg)
                        if n.type in ("self","identifier") and syntax.txt(n) in task.decl.params}
        related = []
        for q, text in goals:
            goal_vars = {syntax.txt(n) for n in syntax.rep.walk(q) if n.type in ("identifier","self")}
            same = set().union(*(heads for role,_,heads in outputs if role=="ensures")) & predicate_names(q)
            if actual_roots & goal_vars or same:
                related.append((len(same),text))
        facts = [t for role,t,_ in outputs if role=="ensures"]
        if not related or not facts or len(facts)+len(related)<3:
            continue
        related.sort(key=lambda x:-x[0])
        group = dict(kind="branch and call",under=path,at=compact(syntax.txt(call)),
                     entry=[t for role,t,_ in outputs if role=="requires"][:3],
                     after=facts[:4],target=[t for _,t in related[:3]])
        yield (max(k for k,_ in related), len(related), len(facts)),group


def rule_groups(task):
    """Backward-match a conclusion; retain jointly required premises under one substitution."""
    target,cat = task.decl,task.view.cat
    givens = list(join.atoms(clauses(target,"requires")))
    bank = join.table(join.Fact(syntax.txt(n)) for n in givens)
    for goal in clauses(target,"ensures"):
        for d in cat.rules:
            if d.library or d is target or not cat.call_owner(d,target):
                continue
            for rule in join.rules(d):
                if len(rule.pre)<2:
                    continue
                seed = join.unify(rule.post,goal,rule.variables,{})
                if seed is None:
                    continue
                for env,used in join.joins(rule,seed,bank)[:1]:
                    known = {join.j.normalized(f.text) for f in used}
                    if not used:
                        continue
                    try:
                        pre = [join.j.fs.replace(q,env) for q in rule.pre]
                    except ValueError:
                        continue
                    needs = list(dict.fromkeys(q for q in pre if join.j.normalized(q) not in known))
                    if len(needs)<2 or len(needs)>5 or join.circular(syntax.txt(goal),needs):
                        continue
                    holes = [p for p in rule.variables if p not in env]
                    group = dict(kind="premises of one rule",rule=cat.call_owner(d,target),
                                 bind=env,remaining_parameters=holes,requires_together=needs,
                                 matched=[f.text for f in used][:3])
                    yield (-len(holes), len(used),-len(needs)),group


def relation_group(task):
    """Breadth-first expansion of exact shared endpoints in the same predicate context."""
    cat,target = task.view.cat,task.decl
    for goal in clauses(target,"ensures"):
        for rel,shape,start,end,_,_ in relations(goal):
            if not composition(cat,rel):
                continue
            edges = {}
            backwards = []
            for d in cat.rules:
                if d is target or d.library or not cat.call_owner(d,target):
                    continue
                holes = {k:ty for k,ty in d.params.items() if target.params.get(k)!=ty}
                for q in clauses(d,"ensures"):
                    for name,s,left,right,_,_ in relations(q):
                        if (name,s)==(rel,shape):
                            a,b = join.j.normalized(left),join.j.normalized(right)
                            if b==join.j.normalized(end) and not (set(holes)&set(re.findall(r"\w+",right))):
                                backwards.append((d,left,holes))
                            if a!=b and not holes:
                                edges.setdefault(a,[]).append((b,d,right))
            source,dest = join.j.normalized(start),join.j.normalized(end)
            queue=deque([(source,[])])
            seen={source}
            best=[]
            while queue:
                at,path=queue.popleft()
                if len(path)>len(best):
                    best=path
                if at==dest or len(path)>=4:
                    if at==dest:
                        best=path
                        break
                    continue
                for nxt,decl,right in edges.get(at,()):
                    if nxt not in seen:
                        seen.add(nxt)
                        queue.append((nxt,[*path,(decl,right)]))
            if len(best)>=2:
                given={join.j.form(g) for g in join.atoms(clauses(target,"requires"))}
                return dict(kind="contract chain",relation=rel,
                            steps=[dict(call=cat.call_owner(d,target)+"("+", ".join(d.params)+")",
                                        reaches=compact(right),requires=[compact(syntax.txt(q)) for q in join.atoms(clauses(d,"requires")) if join.j.form(q) not in given])
                                   for d,right in best],reaches_target=join.j.normalized(best[-1][1])==dest)
            if best and backwards:
                given={join.j.form(g) for g in join.atoms(clauses(target,"requires"))}
                def premises(d):
                    return [compact(syntax.txt(q)) for q in join.atoms(clauses(d,"requires")) if join.j.form(q) not in given]
                options=[]
                for d,left,holes in backwards:
                    if d is best[0][0]:
                        continue
                    options.append(dict(rule=cat.call_owner(d,target),witness=holes,
                                        from_state=compact(left),also_requires=premises(d)))
                if options:
                    return dict(kind="contract endpoints with a missing link",relation=rel,
                                prefix=[dict(rule=cat.call_owner(d,target),reaches=compact(t),also_requires=premises(d)) for d,t in best],
                                target_side=options[:3],connect="Supply a bridge from the prefix endpoint to a target-side premise under the appropriate case; bind its witness.")


def select(task,body):
    groups=branch_groups(task,body)
    for _,group in sorted(groups,key=lambda item:item[0],reverse=True):
        if len(str(group))<=3000:
            return group
    if task.decl.mode=="proof":
        for _,group in sorted(rule_groups(task),key=lambda item:item[0],reverse=True):
            if len(str(group))<=3000:
                return group
        chain=relation_group(task)
        if chain and len(str(chain))<=3000:
            return chain
    return None


def local_places(node):
    """Actual local names and field places; retain binding identity across shadowing."""
    from proof_dependencies import binding
    _,args=call_parts(node)
    places=set()
    for arg in args:
        for n in syntax.rep.walk(arg):
            name=syntax.txt(n)
            if n.type=="identifier" and n.parent and syntax.arg(n.parent,"function")!=n:
                places.add((name,binding(name,n)))
            elif n.type=="field_expression":
                places.add((compact(name),None))
    let=next((n for n in enclosing(node) if n.type in ("block","let_declaration")),None)
    if let and let.type=="let_declaration" and syntax.arg(let,"value")==node:
        pat=syntax.arg(let,"pattern")
        if pat and pat.type=="identifier":
            places.add((syntax.txt(pat),let.start_byte))
    return places


def extend(task,body,group):
    if group["kind"]=="branch and call":
        calls=statements(body)
        site=next(n for n in calls if compact(syntax.txt(n))==group["at"] and branch_path(n)==group["under"])
        keys=local_places(site)
        path=branch_path(site)
        linked=[]
        for node in calls:
            other=branch_path(node)
            if node==site or path[:len(other)]!=other and other[:len(path)]!=path:
                continue
            common=keys & local_places(node)
            name,args=call_parts(node)
            ds=[d for d in task.view.cat.byname.get(name,()) if not d.library and
                d.mode in ("exec","proof") and len(d.params)==len(args) and d is not task.decl]
            if common and len(ds)==1:
                decl=ds[0]
                entry=dict(at=compact(syntax.txt(node)),under=other,shared=sorted(k for k,_ in common),
                           signature=decl.key+"("+", ".join(decl.params)+")",
                           ensures=[compact(syntax.txt(q)) for q in clauses(decl,"ensures")][:3])
                if len(str(entry))<=1250:
                    linked.append((abs(node.start_byte-site.start_byte),node.start_byte,entry))
        group["adjacent_calls"]= [e for _,_,e in sorted(sorted(linked,key=lambda t:t[0])[:3],key=lambda t:t[1])]
        # The same destructured return component can feed several target predicates.
        atoms=list(target_atoms(task.decl))
        seeds=[(node,text) for node,text in atoms if text in group["target"]]
        for node,text in atoms:
            prefix=text.removesuffix(compact(syntax.txt(node))).strip()
            if not prefix or text in group["target"]:
                continue
            binders=set(re.findall(r"[A-Za-z_]\w*",prefix.split("=")[0]))-{"let","mut"}
            used={syntax.txt(n) for n in syntax.rep.walk(node) if n.type=="identifier"}
            if any(t.startswith(prefix) and used & binders & {syntax.txt(n) for n in syntax.rep.walk(seed) if n.type=="identifier"} for seed,t in seeds):
                group["target"].append(text)
    elif group["kind"]=="premises of one rule":
        # Look up exact functions in the actual substitution, in index visibility scope.
        names=set(re.findall(r"(\w+)\s*\("," ".join(group["bind"].values())))
        entries=[e for e in task.index.rows if not e.library and e.name in names and "spec fn" in e.content]
        group["bound_definitions"]=[e.content for e in sorted(entries,key=lambda e:len(e.content)) if len(e.content)<=1400][:3]
    return group
