"""Prove a grounded call's premises in their own binder scopes before applying the call."""
import argparse
from pathlib import Path
import re
import subprocess
import time

import inverse_trial as trial
import observable_cuts as observations

binding, f = trial.binding, trial.shape
p, fs = f.p, f.fs
OUT = trial.sc.p.STUDY / '04-results/20261120-017/01-outputs'


class VisibleDefinitions(fs.Focus):
    def __init__(self, cat, target, types, scope):
        super().__init__(cat, target)
        self.types = types
        self.scope = scope
        self.used.update(scope)

    def resolve(self, fn, args, method):
        local = super().resolve(fn, args, method)
        if local or not method or not args:
            return local
        receiver = self.types.infer(args[0], self.scope)
        owner, actual_types = observations.type_parts(receiver)
        if not owner:
            return None
        definitions = []
        for d in self.cat.byname.get(fs.text(fn), []):
            base, formals = observations.type_parts(d.owner)
            if not d.library or not d.public or d.mode != 'spec' or base != owner or len(args) != len(d.params):
                continue
            body = p.arg(d.node, 'body')
            if body is None or not re.search(rb'\bopen\b', d.node.text[:body.start_byte-d.node.start_byte]):
                continue
            children = [c for c in body.named_children if c.type not in f.sr.COMMENTS]
            if len(children) == 1 and len(children[0].text) <= 1400:
                subst = dict(zip(d.params, args))
                subst.update((a,b) for a,b in zip(formals,actual_types) if a.isidentifier())
                definitions.append(fs.replace(children[0], subst))
        return definitions[0] if len(definitions)==1 else None


def access_evidence(factor, scope, types):
    steps = []
    for statement in [factor['goal'], *factor['guards']]:
        ast = fs.node(statement)
        if ast is None:
            continue
        for n in p.rep.walk(ast):
            if n.type != 'index_expression' or len(n.named_children)!=2:
                continue
            container, position = map(fs.text, n.named_children)
            ty = types.infer(container, scope)
            if ty.startswith('Seq<'):
                premise = '0 <= '+position+' < ('+container+').len()'
                value = '('+container+').contains('+fs.text(n)+')'
            elif ty.startswith('Map<'):
                premise = '('+container+').dom().contains('+position+')'
                value = '('+container+').contains_pair('+position+', '+fs.text(n)+')'
            else:
                continue
            step = 'if '+premise+' { assert('+value+'); }'
            if step not in steps:
                steps.append(step)
    return steps[:6]


def evidence(focus, types, scope, goal, known):
    leaves = []
    f.pieces(focus, goal, {}, [], leaves)
    fragments = []
    for leaf in leaves[:6]:
        extended = {**scope, **leaf['bind']}
        steps = access_evidence(leaf, extended, types)
        leaf['trigger'] = f.trigger(leaf)
        term = fs.node(leaf['goal'])
        if term is not None:
            demand = binding.pattern(term, ())
            for rule in known:
                head = fs.node(rule['goal'])
                if head is None or not rule['bind']:
                    continue
                subst = {}
                if not binding.terms.unify(binding.pattern(head, rule['bind']), demand, subst):
                    continue
                if set(rule['bind']) != set(subst):
                    continue
                values = {k:binding.terms.show(v) for k,v in subst.items()}
                local = dict(goal=f.sr.substitute(rule['goal'], values), bind={},
                             guards=[f.sr.substitute(g, values) for g in rule['guards']])
                steps.append(f.wrap(local, ''))
                if len(steps)>=8:
                    break
        # A bare ground assertion also instantiates the caller's known facts in this scope.
        if steps or leaf['guards'] or leaf['bind']:
            fragments.append(f.wrap(leaf, '\n'.join(steps)))
    fragments.append('assert(('+goal+'));')
    return '\n'.join(dict.fromkeys(fragments))


def routes(cat, target, space):
    index = binding.Contracts(cat,target)
    types = observations.Types(cat,target)

    def derive(scope, fac, answer):
        chosen = binding.suggestions(answer, fac)
        focus = VisibleDefinitions(cat, target, types, scope)
        known = []
        for given in [*space['pre'], *fac['guards']][:8]:
            f.pieces(focus, given, {}, [], known)
        out = []
        goals = [(fac['goal'], None)]
        for plan in (answer or {}).get('plans', []):
            for cut in plan['facts']:
                if cut not in [previous for _,previous in goals]:
                    goals.append((cut['goal'], cut))
        # Also try the local obligation directly using the same scoped elimination rules.
        direct = evidence(focus,types,scope,fac['goal'],known)
        for goal, cut in goals[:7]:
            env = {**scope, **(cut['bind'] if cut else {})}
            for edge in index.match(goal, env, chosen):
                if not edge['guards'] or len(edge['guards'])>4:
                    continue
                # A rule requiring the conclusion itself does not reduce this obligation.
                if any(f.sr.compact(g)==f.sr.compact(goal) for g in edge['guards']):
                    continue
                body = '\n'.join([*(evidence(focus,types,env,g,known) for g in edge['guards']),edge['call']])
                if len(body)<=6000:
                    out.append(f.wrap(cut,body) if cut else body)
        original = binding.derivations(index, scope, fac, answer)
        return list(dict.fromkeys([*out[:1],direct,*original[:1],*out[1:],*original[1:]]))
    return derive


def check_module(work, meta, raw, space, fac, body, seconds):
    # Verus filters declarations by a single glob. Put all generated helpers in the same suffix class.
    names = set(re.findall(r'\bproof fn (fact_induct_[0-9a-f]+)\b',body))
    if names:
        body = re.sub(r'\bfact_induct_[0-9a-f]+\b',
                      lambda m:m[0]+'_for_'+meta['name'] if m[0] in names else m[0],body)
    (work/meta['file']).write_bytes(f.source(raw,space,body,fac).encode())
    start=time.monotonic()
    try:
        rec=trial.sc.p.verify(work,meta['file'],meta['name'],timeout=seconds)
    except subprocess.TimeoutExpired:
        return dict(accepted=False,seconds=time.monotonic()-start,timeout=True)
    checked=re.search(r'(\d+) verified, 0 errors',rec['summary'])
    ok=rec['verified'] and checked and int(checked[1])>=1+len(names)
    return dict(accepted=bool(ok),seconds=time.monotonic()-start,timeout=False)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('group',choices=('development','new','cortenmm','file'))
    ap.add_argument('--source',type=Path)
    ap.add_argument('--target')
    ap.add_argument('--bank',type=Path)
    ap.add_argument('--seconds',type=int,default=300)
    a=ap.parse_args()
    if a.group=='cortenmm':
        trial.repository(routes,OUT,check_module)
    elif a.group=='file':
        import json
        row=dict(task=a.target,group='file',benchmark='VeruSAGE-Bench')
        print(json.dumps(trial.source_search(row,a.source.read_bytes(),trial.read(a.bank) if a.bank else {},a.seconds,routes),
                         ensure_ascii=False))
    else:
        trial.evaluate(a.group,routes,OUT)
