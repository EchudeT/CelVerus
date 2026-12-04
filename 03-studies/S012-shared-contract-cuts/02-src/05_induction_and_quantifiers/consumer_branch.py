"""Turn a sufficient input guard into a fixed positive branch and an open complement."""
from induction_frames import j,p,ind


def input_guard(text,target):
    node=j.parse_formula(text)
    if node is None:
        return False
    def input_term(n):
        n=p.unwrap(n)
        if n.type in ("identifier","self"):
            return j.fs.text(n) in target.params
        if n.type in ("boolean_literal","integer_literal"):
            return True
        app=ind.spec_application(n)
        if app and app[2] and len(app[1])==1 and (app[0]=="len" or app[0].startswith("is_")):
            return input_term(app[1][0])
        if n.type=="field_expression":
            return input_term(p.arg(n,"value"))
        if n.type=="type_cast_expression":
            return input_term(p.arg(n,"value"))
        if n.type=="binary_expression":
            return all(input_term(p.arg(n,k)) for k in ("left","right"))
        return False
    return node.type in ("binary_expression","call_expression") and input_term(node)


def branch(guard,seed,fragment):
    return "{\nif "+guard+" {\n"+seed.strip()[1:-1].strip()+"\n} else {\n"+fragment+"\n}\n}"
