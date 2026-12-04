"""Lower local certificates into the caller while retaining the source quantifier's SMT patterns."""
import obligation_factor as first

frames,card=first.frames,first.card
p,fs=first.p,first.fs


def lower_block(text):
    parser=p.rep.syntax()
    tree=parser.parse(("verus! { proof fn local() {\n"+text+"\n} }").encode()).root_node
    if tree.has_error:
        return [text]
    fn=next(n for n in p.rep.walk(tree) if n.type=="function_item")
    block=p.arg(fn,"body")
    items=first.lib.children(block)
    if len(items)==1 and items[0].type=="expression_statement":
        children=first.lib.children(items[0])
        if len(children)==1 and children[0].type=="proof_block":
            # A proof context is already established by the program. Keep the enclosed scope
            # for the complete alternative and expose its statements for subspace enumeration.
            inner=next(c for c in children[0].named_children if c.type=="block")
            stmts=[c.text.decode() for c in first.lib.children(inner) if c.text.strip()!=b";"]
            return [inner.text.decode(),"\n".join(stmts),*stmts]
    return [text]


def pieces(response):
    return first.distinct(v for item in first.pieces(response) for v in lower_block(item))[:12]


def quantified_head(raw):
    n=fs.node(raw)
    if n is None or n.type!="quantifier_expression" or not n.text.startswith(b"forall"):
        return None
    body=p.arg(n,"body")
    data=n.text
    if body.type=="binary_expression":
        op=p.arg(body,"operator")
        if op is not None and op.text==b"==>":
            lo,hi=op.start_byte-n.start_byte,op.end_byte-n.start_byte
            data=data[:lo]+b" implies "+data[hi:]
    return "assert "+data.decode()+" by {"


def options(f,local,anchored,available):
    static,guided=first.options(f,local,anchored,available)
    patterns=[]
    # The original AST is authoritative for both explicit triggers and binder attributes.
    original=next((n.text.decode() for n in first.j.clauses(f.target,"ensures") if first.formula(n)==f.post),f.post)
    specs=[(original,f.bind,f.guards,f.goal)]
    for instance in f.calls:
        for premise in instance.needs:
            bind,guards,goal=first.quant(premise)
            if bind:
                specs.append((premise,bind,guards,goal))
    for raw,bind,guards,goal in specs:
        if bind and (exact:=quantified_head(raw)):
            generated=first.wrap(bind,guards,goal,"").partition(" by {")[0]+" by {"
            patterns.append((generated,exact))
    def lower(body):
        for source,replacement in patterns:
            body=body.replace(source,replacement)
        return body
    return first.distinct(map(lower,static)),first.distinct(map(lower,guided))
