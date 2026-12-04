"""Compose loop-head, loop-exit and collection-prefix relations from source updates."""
from dataclasses import dataclass, field
import operator
import re

import interface_trial_run as base

p = base.sc.p
ARITH = {'+':operator.add, '-':operator.sub, '*':operator.mul, '%':operator.mod,
         '==':operator.eq, '!=':operator.ne, '<':operator.lt, '>':operator.gt,
         '<=':operator.le, '>=':operator.ge}


def txt(node):
    return node.text.decode()


def plain(text):
    return re.sub(r'\s+', ' ', text).strip()


def symbol(text, name, value):
    return re.sub(r'\b'+re.escape(name)+r'\b', lambda _:value, text)


def combine(left, op, right):
    if op in ARITH and re.fullmatch(r'-?\d+',left) and re.fullmatch(r'-?\d+',right):
        if op != '%' or int(right)>0 and int(left)>=0:
            value = ARITH[op](int(left), int(right))
            return str(value).lower()
    if op in ('+', '-') and right=='0':
        return left
    if op=='+' and left=='0':
        return right
    if op=='*' and '0' in (left,right):
        return '0'
    if op=='*' and '1' in (left,right):
        return right if left=='1' else left
    return '('+left+' '+op+' '+right+')'


def unwrap(node):
    while node is not None and node.type in ('parenthesized_expression','type_cast_expression','expression_statement','declaration_with_attrs'):
        if node.type=='declaration_with_attrs':
            node=node.named_children[-1]
        else:
            node = p.arg(node,'value') if node.type=='type_cast_expression' else node.named_children[0]
    return node


def binary(node):
    left, right = p.arg(node,'left'), p.arg(node,'right')
    if left is None or right is None:
        return None
    op = node.text[left.end_byte-node.start_byte:right.start_byte-node.start_byte].decode().strip()
    return left,op,right


def write(node):
    node = unwrap(node)
    if node.type=='let_declaration':
        name, val = p.arg(node,'pattern'),p.arg(node,'value')
        if val and name.type=='identifier':
            return txt(name),'=',val
    if node.type in ('assignment_expression','compound_assignment_expr'):
        left,op,right = binary(node)
        return plain(txt(left)),op,right
    if node.type=='call_expression':
        fn, args = p.arg(node,'function'),p.arg(node,'arguments').named_children
        if fn.type=='field_expression' and txt(p.arg(fn,'field'))=='set' and len(args)==2:
            return txt(p.arg(fn,'value'))+'['+txt(args[0])+']','=',args[1]
    return None


@dataclass
class State:
    scalars: dict = field(default_factory=dict)
    arrays: dict = field(default_factory=dict)

    def read(self, node):
        node = unwrap(node)
        name = plain(txt(node))
        if name in self.scalars:
            return self.scalars[name]
        if node.type=='binary_expression':
            left,op,right = binary(node)
            return combine(self.read(left),op,self.read(right))
        if node.type=='index_expression' and len(node.named_children)==2:
            seq, index = node.named_children
            if txt(seq) in self.arrays:
                binder, expr, _ = self.arrays[txt(seq)]
                return symbol(expr,binder,self.read(index))
        return name


def updates(block, state):
    for child in block.named_children:
        node = unwrap(child)
        if node.type=='if_expression':
            test = state.read(p.arg(node,'condition'))
            branch = p.arg(node,'consequence') if test=='true' else p.arg(node,'alternative') if test=='false' else None
            if branch is not None:
                if branch.type=='else_clause':
                    branch=branch.named_children[-1]
                yield from updates(branch,state)
            continue
        item = write(node)
        if item:
            yield item


def delta(name, op, rhs, state):
    if op in ('+=','-='):
        step=state.read(rhs)
        return step if op=='+=' else combine('0','-',step)
    rhs = unwrap(rhs)
    if rhs.type=='binary_expression':
        left,op,right = binary(rhs)
        if plain(txt(left))==name and op in ('+','-'):
            step=state.read(right)
            return step if op=='+' else combine('0','-',step)
        if plain(txt(right))==name and op=='+':
            return state.read(left)
    return None


def quantified(array, binder, lo, hi, value):
    return f'forall|{binder}: int| {lo} <= {binder} < {hi} ==> {array}[{binder}] == {value}'


def target_phases(decl, raw):
    block=p.arg(decl.node,'body')
    if block is None:
        return []
    children=[unwrap(c) for c in block.named_children if 'comment' not in c.type]
    if not any(c.type=='while_expression' for c in children):
        return []
    binder='phase_index'
    while binder.encode() in raw:
        binder+='_'
    state=State()
    result=[]
    pre=[plain(txt(n)) for n in base.method.f.clauses(decl,'requires')]
    post=[plain(txt(n)) for n in base.method.f.clauses(decl,'ensures')]
    for loop in children:
        if loop.type!='while_expression':
            item=write(loop)
            if item:
                name,op,val=item
                if op=='=':
                    state.scalars[name]=state.read(val)
                else:
                    state.scalars.pop(name,None)
            continue
        cond=unwrap(p.arg(loop,'condition'))
        if cond.type!='binary_expression' or any('invariant' in c.type for c in loop.named_children):
            return []
        lhs,op,rhs=binary(cond)
        cursor=txt(lhs)
        if lhs.type!='identifier' or op not in ('<','!=') or state.scalars.get(cursor)!='0':
            return []
        upper=state.read(rhs)
        body=p.arg(loop,'body')
        if any(n.type in ('while_expression','loop_expression','for_expression','break_expression')
               for n in p.rep.walk(body)):
            return []
        # Preserve source order in the symbolic state, and restrict this rule to forward unit cursors.
        entering=dict(state.scalars)
        state.scalars.pop(cursor,None)
        actions=list(updates(body,state))
        increments=[(sign,v) for name,sign,v in actions if name==cursor]
        if len(increments)!=1 or delta(cursor,*increments[0],state)!='1':
            return []
        rawbody=txt(body)
        writes={name for name,_,_ in actions}
        arrays_written={m[1] for m in re.finditer(r'\b(\w+)\.(?:set|push|clear|insert|remove)\s*\(',rawbody)}
        common=[f'0 <= {cursor} <= {upper}']
        for assertion in pre:
            # A set at a position preserves the length. Verus proves each retained frame.
            frame=re.sub(r'\bold\((\w+)\)\.len\(\)',r'\1.len()',assertion)
            if any(re.search(r'\b'+re.escape(seq)+r'\s*\.(?:push|clear|insert|remove)\s*\(',txt(block))
                   for seq in re.findall(r'\bold\((\w+)\)\.len\(\)',assertion)):
                continue
            if len(frame)<480:
                common.append(frame)
        for k,v in entering.items():
            if k!=cursor and k not in writes and k!=v:
                common.append(f'{k} == {v}')
        exact=[]
        new_arrays={}
        new_scalars={}
        for seq,(j,value,end) in state.arrays.items():
            lower=cursor if seq in arrays_written else '0'
            common.append(quantified(seq,j,lower,end,value))
        for name,sign,expr in actions:
            if name==cursor:
                continue
            slot=re.fullmatch(r'(\w+)\[\s*'+re.escape(cursor)+r'\s*\]',name)
            if slot:
                seq=slot[1]
                value=symbol(state.read(expr),cursor,binder)
                if len(value)<200:
                    exact.append(quantified(seq,binder,'0',cursor,value))
                    new_arrays[seq]=(binder,value,upper)
                continue
            step=delta(name,sign,expr,state)
            if name in entering and step is not None and not re.search(r'\b'+re.escape(cursor)+r'\b',step):
                relation=combine(entering[name],'+',combine(step,'*',cursor))
                exact.append(f'{name} == {relation}')
                new_scalars[name]=symbol(relation,cursor,'('+upper+')')
        goals=[]
        for seq in re.findall(r'\b(\w+)\.push\s*\(',rawbody):
            goals.append(f'{seq}.len() == {cursor}')
        # Instantiate the exit observation only on indices already visited at this header.
        for goal in post:
            m=re.match(r'(forall\s*\|\s*(\w+)\s*:\s*(?:int|nat)\s*\|)(.*?)(==>)(.*)',goal)
            if m and re.search(r'\b'+re.escape(m[2])+r'\s*<',m[3]):
                prefix=re.sub(r'(\b'+re.escape(m[2])+r'\s*<\s*)(?:[A-Za-z_]\w*(?:@?\.len\(\))?)',
                              lambda found:found[1]+cursor,m[3],count=1)
                if prefix!=m[3]:
                    goals.append(m[1]+' '+prefix+' ==> '+m[5])
        result.append(dict(at=body.start_byte, common=common, exact=exact, goals=goals,
                           guard=plain(txt(cond)), edits=[name for name in sorted(writes) if name!=cursor]))
        state.scalars={name:v for name,v in entering.items() if name not in writes and name!=cursor}
        state.scalars.update(new_scalars)
        state.scalars[cursor]=upper
        state.arrays={k:v for k,v in state.arrays.items() if k not in arrays_written}
        state.arrays.update(new_arrays)
    return result


FAMILIES=(('evolve modified observations',('exact',)),('restrict the exit relation to the visited prefix',('goals',)),
          ('combine both observations',('exact','goals')))


def generate(raw):
    cat=base.sc.Catalog.from_extracted(raw,base.sc.ext.LIBRARY)
    sites=[]
    for d in cat.target_by_pos.values():
        if d.mode=='exec' and d.name!='main':
            sites.extend(target_phases(d,raw))
    if not sites:
        return [],None
    ambiguous=next((s for s in sites if s['exact'] and s['goals']),None)
    pivot=ambiguous or next((s for s in sites if s['exact'] or s['goals']),sites[0])
    def compile_plan(axes, rest):
        modified=raw
        for site in sorted(sites,key=lambda s:-s['at']):
            enabled=axes if site is pivot else rest
            clauses=list(dict.fromkeys([*site['common'],*(v for a in enabled for v in site[a])]))
            text='\n invariant\n  '+',\n  '.join(clauses)+',\n'
            pos=site['at']
            modified=modified[:pos]+text.encode()+modified[pos:]
        return modified
    candidates=[]
    seen_families=set()
    for label, axes in FAMILIES:
        bodies=tuple(dict.fromkeys(compile_plan(axes,rest) for _,rest in FAMILIES))
        if bodies not in seen_families:
            seen_families.add(bodies)
            candidates.append((label,bodies))
    question=None
    if ambiguous and len(candidates)>1:
        lines=['Choose at most two relation families. Reply {"pick":[0]}.',
               'Guard '+ambiguous['guard'], 'Writes '+', '.join(ambiguous['edits'])]
        for axis in ('exact','goals'):
            example=next((x for x in ambiguous[axis] if len(x)<360),None)
            if example:
                lines.append(axis+' '+example)
        lines.extend(f'{i} {label}' for i,(label,_) in enumerate(candidates))
        card='\n'.join(lines)
        if len(card)<=1250:
            question=card
    return candidates,question
