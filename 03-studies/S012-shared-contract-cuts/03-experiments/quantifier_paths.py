"""Find short chains of instantiated repository invariants linked by the same concrete observation."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import islice, product
from math import log2
import re

import scoped_relations as sr
from local_cut_search import expr
from observer_helpers import conjunction
from substitution_space import number, parse_formula
from system_contracts import clauses, clean

p = sr.p


@lru_cache(maxsize=2048)
def observations(formula):
    node = parse_formula(formula)
    if node is None:
        return ()
    terms = []
    for n in p.rep.walk(node):
        if n.type in ('call_expression', 'index_expression', 'field_expression'):
            term = re.sub(r'\s+', '', p.txt(n)).replace(',)', ')')
            if 3 < len(term) <= 160:
                terms.append(term)
    return tuple(dict.fromkeys(terms))


def instantiate(premises, values):
    facts = {}
    for q in premises:
        positions = [tuple(k for k, ty in values.items() if sr.comparable(ty, bound))
                     for bound in q.bind.values()]
        for actual in islice(product(*positions), 64):
            env = dict(zip(q.bind, actual))
            claim = sr.substitute(q.formula(), env)
            if claim in facts or len(claim) > 1700:
                continue
            outputs = {sr.substitute(a, env) for a in observations(q.conclusion)}
            inputs = {sr.substitute(a, env) for a in observations(q.antecedent)} if q.antecedent else set()
            if outputs:
                facts[claim] = (outputs, inputs, q.path)
    return facts


def paths(goal, givens, facts):
    targets = set(observations(goal))
    known = set().union(*(observations(g) for g in givens))
    if not targets or not facts:
        return []
    count = Counter(a for outs, ins, _ in facts.values() for a in (outs | ins))
    weight = {a: (1 + log2((len(facts)+1)/(n+1))) * min(3.0, 1 + len(a)/48)
              for a, n in count.items()}
    producers = defaultdict(list)
    for claim, (out, _, _) in facts.items():
        for atom in out:
            producers[atom].append(claim)
    def strength(atoms):
        return sum(sorted((weight[a] for a in atoms if a in weight), reverse=True)[:2])
    goals = sorted((c for c, (out, _, _) in facts.items() if out & targets),
                   key=lambda c: (-strength(facts[c][0] & targets), len(c), c))[:12]
    proposals = defaultdict(dict)
    for end in goals:
        out, ins, _ = facts[end]
        initial = strength(out & targets)
        # A second occurrence in the consequent can be the other side of an equivalence.
        frontier = sorted((ins | out) - targets, key=lambda a: (-weight[a], a))[:12]
        for pivot in frontier:
            offers = []
            for source in producers[pivot]:
                if source == end:
                    continue
                src_out, src_in, _ = facts[source]
                support = (src_in | (src_out - {pivot})) & known
                rank = initial + weight[pivot] + strength(support) - (len(end) + len(source))/1500
                offers.append((rank, (source, end)))
            for rank, chain in sorted(offers, key=lambda z: (-z[0], z[1]))[:3]:
                proposals[pivot][chain] = rank
        for atom in sorted((out & targets), key=lambda a: (-weight[a], a))[:1]:
            proposals[atom][(end,)] = initial + strength(ins & known)
    options = []
    for pivot, routes in proposals.items():
        chains = sorted(routes, key=lambda c: (-routes[c], len(c), c))[:3]
        options.append(dict(pivot=pivot, chains=[list(c) for c in chains], rank=routes[chains[0]]))
    return sorted(options, key=lambda o: (-o['rank'], o['pivot']))[:4]


def build(cat, target):
    if not target or target.mode != 'proof' or target.result:
        return None
    premises = sr.positive_scopes(cat, target, 'requires', max_depth=7, max_nodes=900, max_scopes=80)
    if not premises:
        return None
    pre = [clean(p.txt(n)) for n in clauses(target, 'requires')]
    post = [clean(p.txt(n)) for n in clauses(target, 'ensures')]
    if not post:
        return None
    scoped = sr.positive_scopes(cat, target, 'ensures')[:3]
    candidates = []
    for q in [None, *scoped]:
        goal = q.conclusion if q else conjunction(post)
        if len(goal)>600:
            continue
        guard = q.antecedent if q else ''
        facts = instantiate(premises, {**target.params, **(q.bind if q else {})})
        options = paths(goal, pre + [guard], facts)
        if options:
            candidates.append((options[0]['rank'], goal, q, facts, options))
    if not candidates:
        return None
    _, goal, scope, facts, options = max(candidates, key=lambda c:c[0])
    used = {claim for option in options for chain in option['chains'] for claim in chain}
    body = p.arg(target.node, 'body')
    return dict(goal=goal, guard=scope.antecedent if scope else '',
                bind=scope.bind if scope else {}, params=target.params, given=pre,
                options=options, paths={k:list(facts[k][2]) for k in sorted(used)},
                base=p.txt(body), region=[body.start_byte, body.end_byte],
                universals=len(premises), ground_instances=len(facts))


def question(space):
    if len(space['options'])<2:
        return None
    lines=['Choose up to TWO intermediate observations linking the givens to this scoped goal. '
           'Behind each observation the verifier will try all retained chains of invariant instances. '
           'Optionally add one Boolean fact at the link. Return only {"plans":[{"pivot":0,"fact":""}]}.',
           'Goal '+space['goal']]
    if space['guard']:
        lines.append('Guard '+space['guard'])
    given = sorted(space['given'],key=lambda x:(-len(set(sr.IDENT.findall(x)) & set(sr.IDENT.findall(space['goal']))), len(x)))
    lines.extend('Given '+g for g in given[:3] if len(g)<=240)
    lines.extend(str(i)+' '+o['pivot'] for i,o in enumerate(space['options']))
    card='\n'.join(lines)
    return card if len(card)<=1950 else None


def decode(space, reply):
    if not isinstance(reply,dict) or not isinstance(reply.get('plans'),list):
        return []
    plans=[]
    for plan in reply['plans'][:2]:
        if isinstance(plan, dict):
            i=number(plan.get('pivot'),'P',len(space['options']))
            if i is not None:
                plans.append((i,expr(plan.get('fact')) or ''))
    return plans


def packages(space, plans):
    for index, intermediate in plans:
        for chain in space['options'][index]['chains']:
            for expose in (False,True):
                if expose:
                    claims=list(dict.fromkeys(a for c in chain for a in space['paths'][c]))
                else:
                    claims=[]
                claims.extend(chain)
                if intermediate:
                    claims.insert(len(claims)-1,intermediate)
                body='\n'.join('assert(('+v+'));' for v in claims)
                if space['bind']:
                    body=sr.introduced(sr.Quant(space['bind'], space['guard'], space['goal'], ()),body)
                yield '{\n'+body+'\n'+space['base'][1:]
