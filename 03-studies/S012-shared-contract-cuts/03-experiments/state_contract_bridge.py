"""Align two observations, then join visible contracts on a supplied two-state relation."""

from itertools import product

import recursive_residuals as rec

join, app, fs, sr, p = rec.j, rec.app, rec.fs, rec.sr, rec.p
EQUALITY = {"==", "=~=", "==="}
PLACEHOLDERS = {"before", "after"}


def observations(cat, target, *, size=len, post_limit=2200, goal_limit=420, reserved=PLACEHOLDERS):
    """Open Horn goals only. Keep guards and binders for emitting the eventual proof."""
    facts = [fs.text(a) for pre in app.clauses(target, "requires")
             for a in join.ct.induction.conjuncts(pre)]
    for post in app.clauses(target, "ensures"):
        if size(post.text) > post_limit:
            continue
        for bind, guards, atom in join.split(post):
            scope = {**target.params, **bind}
            if bind.keys() & target.params.keys() or reserved & scope.keys():
                continue
            goal = fs.text(atom)
            local = join.unique([*map(fs.text, guards), *facts])
            if size(goal) > goal_limit:
                continue
            yield scope, bind, list(map(fs.text, guards)), goal, local


def comparison_points(goal, facts, scope):
    """Compare corresponding operands of public pre/post predicates, or of the goal itself."""
    root = fs.node(goal)
    if root is None:
        return
    pairs = []
    indexed = {}
    for node in [root, *(n for f in facts if len(f) <= 450 and (n := fs.node(f)) is not None)]:
        terms = {join.form(x): fs.text(x) for x in join.subterms(node)}
        indexed.update(terms)
        if node == root:
            continue
        pairs.extend((a, b, 2) for b, a in join.ct.holes(join.form(root), join.form(node)))
    form = join.form(root)
    if form[0] in EQUALITY | {"<==>", "==>","<=", "<", ">=", ">"} and len(form) == 3:
        left, right = form[1:]
        pairs.extend((a, b, 1) for a,b in join.ct.holes(left, right))
        pairs.append((left, right, 0))
    for a,b,strength in pairs:
        old, new = indexed.get(a), indexed.get(b)
        if not old or not new or old == new or max(len(old),len(new)) > 165:
            continue
        if not (sr.words(old) & scope.keys() and sr.words(new) & scope.keys()):
            continue
        # At least one observation or a pair of same-sort locals is needed.
        if len(a) == len(b) == 1 and (old not in scope or new not in scope or scope[old] != scope[new]):
            continue
        yield old, new, strength


def build(cat, target):
    if not target or target.mode != "proof" or target.result:
        return None
    ranked = []
    for scope, bind, guards, goal, facts in observations(cat,target):
        for old,new,strength in comparison_points(goal,facts,scope):
            shared = sr.words(old) & sr.words(new)
            clues = sorted((f for f in facts if f != goal and len(f) <= 240),
                           key=lambda f:(-sum(x in f for x in (old,new)), -len(sr.words(f) & (sr.words(old)|sr.words(new))),len(f)))
            rank = (strength, sum(bool(x) for x in [shared]), -len(goal), -len(old)-len(new))
            ranked.append((rank, dict(before=old, after=new, goal=goal, facts=facts, clues=clues,
                                      bind=bind, guards=guards, scope=scope)))
    if not ranked:
        return None
    frame = max(ranked, key=lambda r:r[0])[1]
    cat = cat if isinstance(cat, join.visible_transport.Catalog) else join.visible_transport.Catalog(cat)
    index = join.Index(cat,target,render=app.subst)
    if not index.rows:
        return None
    frame["index"] = index
    goal, old, new = (frame[k] for k in ("goal","before","after"))
    lines = ['Return {"relations":["Boolean expression"]}, at most two. Relate before and after to transport the given facts to the goal. Use both aliases, optionally through a shown observation. Supply only the missing relation.',
             'before = '+old, 'after = '+new, 'Goal: '+goal]
    for s in frame["clues"][:2]:
        if sum(map(len,lines))+len(s) < 930:
            lines.append("Given: "+s)
    # Show how an opaque-looking state is observed, using caller-visible spec definitions only.
    focus = fs.Focus(cat,target)
    for term in (new, old):
        n = focus.reduce(term,fuel=2)
        if n is not None:
            value = fs.text(n)
            if value != term and len(value) <= 160 and sum(map(len,lines))+len(value)+len(term) < 1000:
                lines.append(term+" unfolds to "+value)
    env = frame["scope"]
    in_card = sr.words(" ".join(lines[1:]))
    types = ", ".join(k+": "+v for k,v in env.items() if v and k in in_card)
    if types and len(types) < 160:
        lines.append("Locals: "+types)
    frame["prompt"] = "\n".join(lines)
    frame["vocab"] = sr.words(" ".join(lines[1:])) | PLACEHOLDERS | {"true","false","nat","int","as"}
    return frame


def decode(state, raw):
    rows = raw.get("relations") if isinstance(raw,dict) else None
    if not isinstance(rows,list):
        return []
    result = []
    for value in rows[:2]:
        expr = join.safe.expr(value)
        if expr and len(expr)<=220 and PLACEHOLDERS <= sr.words(expr) <= state["vocab"]:
            result.append(expr)
    return join.unique(result)


def proof(frame, lines):
    inner = "\n".join(lines)
    condition = " && ".join("("+g+")" for g in frame["guards"])
    if frame["bind"]:
        inner = sr.introduced(sr.Quant(frame["bind"],condition,frame["goal"],()),inner)
    elif condition:
        inner = "if "+condition+" {\n"+inner+"\n}"
    return "{\n"+inner+"\n}"


def candidates(frame, proposals):
    """Enumerate the finite product of producer and consumer calls for each relation."""
    templates = join.unique([*proposals, "after == before", "after =~= before"])[:4]
    normalized = join.normalized
    facts = sorted(frame["facts"], key=lambda f:(f not in frame["clues"][:2],len(f)))[:6]
    pool = []
    for template in templates:
        try:
            cut = app.subst(fs.node(template),{k:frame[k] for k in PLACEHOLDERS})
        except ValueError:
            continue
        look = frame["index"].match
        hits = look(cut,facts,frame["scope"])
        exact = [a for a in hits if normalized(a.fact)==normalized(cut)]
        producers = join.unique(a.call for a in [*exact,*hits])[:2]
        downstream = look(frame["goal"],[cut,*facts],frame["scope"])
        consumers = join.unique(a.call for a in downstream if
            any(normalized(v)==normalized(cut) for v in a.needs) or normalized(a.fact)==normalized(frame["goal"]))[:2]
        # The SMT solver can discharge either side without a project call.
        variants = []
        for left,right in product([*producers,None],[*consumers,None]):
            if left and left==right:
                continue
            steps = [s for s in (left,"assert(("+cut+"));",right) if s]
            variants.append(dict(body=proof(frame,steps),relation=template,cut=cut,producer=left,consumer=right))
        pool.append(variants)
    # Round-robin gives each relation one candidate before giving it a second chain.
    seen = set()
    for i in range(max(map(len,pool),default=0)):
        for variants in pool:
            if i < len(variants) and variants[i]["body"] not in seen:
                candidate = variants[i]
                seen.add(candidate["body"])
                yield candidate

