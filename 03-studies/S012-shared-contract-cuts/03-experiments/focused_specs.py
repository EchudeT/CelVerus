"""Expose the logical head of a visible spec, including closure application and record projection."""
import re

import path_induction as p
import scoped_relations as sr
from substitution_space import parse_formula
from system_contracts import clean


def node(text):
    n=parse_formula(text)
    while n is not None and n.type=='block':
        parts=[c for c in n.named_children if c.type not in sr.COMMENTS]
        if len(parts)!=1:
            return None
        n=p.unwrap(parts[0])
    return n


def text(n):
    return clean(p.txt(n))


def replace(n,env):
    if any(len(v)>1000 for v in env.values()):
        raise ValueError('large substitution')
    return sr.render(n,{k:v if sr.IDENT.fullmatch(v) else '('+v+')' for k,v in env.items()})


class Focus:
    def __init__(self,cat,target):
        self.cat=cat
        self.target=target
        self.cache={}
        self.used=set(target.params)
        self.counter=0
        self.steps=0
        self.shapes=0

    def fresh(self):
        while True:
            k='local_obs'+str(self.counter)
            self.counter+=1
            if k not in self.used:
                self.used.add(k)
                return k

    def resolve(self,fn,args,method):
        name=text(fn).split('::<')[0].split('::')[-1]
        defs=[]
        for d in self.cat.byname.get(name,()):
            if d.library or d.mode!='spec' or ('self' in d.params)!=method or len(d.params)!=len(args):
                continue
            if d.module!=self.target.module and not (d.public and self.cat.call_owner(d,self.target)):
                continue
            body=p.arg(d.node,'body')
            if body is None:
                continue
            if d.module!=self.target.module and not re.search(rb'\bopen\b',d.node.text[:body.start_byte-d.node.start_byte]):
                continue
            defs.append(d)
        if len(defs)!=1:
            return None
        d=defs[0]
        body=p.arg(d.node,'body')
        children=[c for c in body.named_children if c.type not in sr.COMMENTS]
        if len(children)!=1 or len(children[0].text)>2200:
            return None
        return self.instantiate(d,children[0],args)

    def instantiate(self,decl,body,args):
        return replace(body,dict(zip(decl.params,args)))

    def reduce(self,raw,fuel=13):
        """Weak-head reduction; leave arguments opaque until a projection or a beta step needs them."""
        key=(raw,fuel)
        if key in self.cache:
            return self.cache[key]
        n=node(raw) if len(raw)<3200 else None
        if n is None or fuel<=0 or self.steps>=1600:
            return n
        self.steps+=1
        value=None
        try:
            if n.type=='field_expression':
                base=self.reduce(text(p.arg(n,'value')),fuel-1)
                if base is not None and base.type=='struct_expression':
                    name=text(p.arg(n,'field'))
                    for field in p.arg(base,'body').named_children:
                        k=p.arg(field,'field')
                        if k is not None and text(k)==name:
                            v=p.arg(field,'value')
                            if v is not None:
                                value=text(v)
                                break
            elif n.type=='call_expression':
                fn=p.arg(n,'function')
                args=[text(c) for c in p.arg(n,'arguments').named_children]
                if fn.type=='field_expression':
                    value=self.resolve(p.arg(fn,'field'),[text(p.arg(fn,'value')),*args],True)
                elif fn.type in ('identifier','scoped_identifier','generic_function'):
                    value=self.resolve(fn,args,False)
                else:
                    callee=self.reduce(text(fn),fuel-1)
                    if callee is not None and callee.type=='closure_expression':
                        names=sr.parameters(p.arg(callee,'parameters'))
                        if len(names)==len(args):
                            value=replace(p.arg(callee,'body'),dict(zip(names,args)))
        except ValueError:
            value=None
        result=self.reduce(value,fuel-1) if value and value!=raw else n
        self.cache[key]=result
        return result

    def shape(self,raw,depth=0):
        result=dict(kind='atom',expr=raw)
        self.shapes+=1
        if self.shapes>280 or depth>7 or len(raw)>1800:
            return result
        orig=node(raw)
        n=self.reduce(raw)
        if n is None or orig is None:
            return result
        if n.type=='quantifier_expression':
            params=next((c for c in n.named_children if c.type=='closure_parameters'),None)
            old=sr.parameters(params) if params is not None else {}
            if not 1<=len(old)<=4:
                return result
            mapping={k:self.fresh() for k in old}
            body=sr.render(p.arg(n,'body'),mapping)
            return dict(kind='forall' if n.text.lstrip().startswith(b'forall') else 'exists',expr=raw,
                        bind={mapping[k]:v for k,v in old.items()},body=body,
                        child=self.shape(body,depth+1))
        sides=p.binary(n,'==>')
        if sides:
            guard,goal=map(text,sides)
            return dict(kind='implies',expr=raw,guard=guard,child=self.shape(goal,depth+1))
        conj=p.binary(n,'&&')
        if conj or n.type=='big_and_expression':
            children=conj or [c for c in n.named_children if c.type not in sr.COMMENTS]
            return dict(kind='and',expr=raw,children=[self.shape(text(v),depth+1) for v in children[:12]])
        eq=p.binary(n,'<==>') or p.binary(n,'==')
        if eq and any(p.unwrap(c).type=='quantifier_expression' for c in eq):
            a,b=map(text,eq)
            return dict(kind='and',expr=raw,children=[dict(kind='implies',expr='('+x+') ==> ('+y+')',guard=x,
                      child=self.shape(y,depth+1)) for x,y in [(a,b),(b,a)]])
        return result
