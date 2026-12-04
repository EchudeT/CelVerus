"""Expose closures along open specification calls without substituting away their captured arguments."""
import re

import premise_relation_search as join

j, p, fs = join.j, join.p, join.fs
sl = join.syntax.obs.old.sl


def bridges(search,goal,consumer,formal,input_type,relation):
    actual_goal = j.parse_formula(goal)
    outer = sl.project.guard.spec_application(actual_goal)
    if not outer:
        return
    for post in j.clauses(consumer,"ensures"):
        expected = sl.project.guard.spec_application(post)
        if not expected or (outer[0],outer[2],len(outer[1]))!=(expected[0],expected[2],len(expected[1])):
            continue
        for expression,argument in zip(outer[1],expected[1]):
            constructor = sl.project.guard.spec_application(argument)
            if constructor:
                for pos,param in enumerate(constructor[1]):
                    if fs.text(param)==formal:
                        yield from expose(search,expression,constructor[0],pos,input_type,relation)


def expose(search,expression,constructor,pos,input_type,relation):
    owner = search.target
    env,lines,seen = {},[],set()
    reserved = j.sr.words(search.original)
    def fresh():
        name = "captured_predicate_"+str(len(lines))
        while name in reserved:
            name += "_"
        return name
    for _ in range(5):
        app = sl.project.guard.spec_application(expression)
        if not app:
            return
        name,args,_ = app
        if name==constructor and pos<len(args):
            literal = p.unwrap(args[pos])
            if literal.type!="closure_expression":
                return
            params = p.arg(literal,"parameters")
            binders = j.sr.parameters(params)
            if len(binders)!=1:
                return
            var, = binders
            body = fs.replace(p.arg(literal,"body"),{k:v for k,v in env.items() if k!=var})
            if owner.owner:
                body = re.sub(r"\bSelf::",owner.owner.split("<")[0]+"::",body)
            alias = fresh()
            lines.extend(["let "+alias+" = |"+var+": "+input_type+"| "+body+";",
                          "assert("+alias+" =~= "+relation+");"])
            yield "\n".join(lines)
            return
        hit = sl.decl_for(search.cat,owner,expression)
        if not hit or hit[0].key in seen:
            return
        decl,actuals = hit
        result = sl.project.spec.simple(decl)
        if result is None:
            return
        seen.add(decl.key)
        bound = {}
        for arg,(key,typ) in zip(actuals,decl.params.items(),strict=True):
            value = fs.replace(arg,env)
            if owner.owner:
                value = re.sub(r"\bSelf::",owner.owner.split("<")[0]+"::",value)
            if "spec_fn" in typ and p.unwrap(arg).type=="closure_expression":
                alias = fresh()
                lines.append("let "+alias+" = "+value+";")
                value = alias
            bound[key] = value
        owner,expression,env = decl,result,bound


def build(search):
    return join.build(search,transport=bridges)


local_choice,constrained = join.local_choice,join.constrained
