"""Turn relational goals and model-proposed cuts into typed pointwise observations in their scope."""
import re
from collections import defaultdict

import obligation_factors as f
import proof_factor_search as kernel
import focused_specs as fs
import focused_search as local
import scoped_relations as sr

p=fs.p


def split_types(s):
    parts=[];at=0;depth=0
    for i,c in enumerate(s):
        if c in '<([':
            depth+=1
        elif c in '>)]':
            depth-=1
        elif c==',' and depth==0:
            parts.append(s[at:i].strip());at=i+1
    return [v for v in [*parts,s[at:].strip()] if v]


def type_parts(ty):
    m=re.fullmatch(r'(\w+)\s*<(.+)>',ty or '')
    return (m[1],split_types(m[2])) if m else (ty,[])


class Types:
    def __init__(self,cat,t):
        self.cat=cat;self.t=t
        self.fields={};self.constants={};self.locals={}
        n=t.node
        while n.parent is not None:
            n=n.parent
        def declarations(n):
            if n.type in ('struct_item','const_item'):
                yield n
            elif n.type!='function_item':
                for c in n.named_children:
                    yield from declarations(c)
        for d in declarations(n):
            name=p.arg(d,'name')
            if name is None:
                continue
            name=fs.text(name)
            if d.type=='const_item':
                typ,val=p.arg(d,'type'),p.arg(d,'value')
                if typ is not None and val is not None:
                    self.constants[name]=(fs.text(typ),fs.text(val))
            else:
                body=p.arg(d,'body');gen=p.arg(d,'type_parameters')
                xs=[]
                for field in body.named_children if body else ():
                    k,ty=p.arg(field,'name'),p.arg(field,'type')
                    if k and ty:
                        xs.append((fs.text(k),fs.text(ty)))
                self.fields[name]=(split_types(fs.text(gen).strip('<>')) if gen else [],xs)
        if t.mode=='exec':
            for d in p.rep.walk(p.arg(t.node,'body')):
                if d.type=='let_declaration':
                    k,v=p.arg(d,'pattern'),p.arg(d,'value')
                    if k and v and sr.IDENT.fullmatch(fs.text(k)):
                        self.locals[fs.text(k)]=fs.text(v)

    def members(self,ty):
        root,args=type_parts(ty)
        names,fields=self.fields.get(root,([],[]))
        return [(k,sr.substitute(v,dict(zip(names,args)))) for k,v in fields]

    def infer(self,raw,env,depth=0):
        if depth>5:
            return ''
        n=fs.node(raw)
        if n is None:
            return ''
        code=fs.text(n)
        if code in env:
            return env[code]
        if code in self.constants:
            return self.constants[code][0]
        if code in self.locals:
            return self.infer(self.locals[code],env,depth+1)
        if n.type=='struct_expression':
            return fs.text(p.arg(n,'name'))
        if n.type in ('view_expression','field_expression'):
            ty=self.infer(fs.text(p.arg(n,'value')),env,depth+1)
            if n.type=='field_expression':
                return dict(self.members(ty)).get(fs.text(p.arg(n,'field')),'')
            ds=[d for d in self.cat.byname.get('view',()) if not d.library and type_parts(d.owner)[0]==type_parts(ty)[0]]
            return ds[0].result if len(ds)==1 else ''
        if n.type=='binary_expression':
            return self.infer(fs.text(p.arg(n,'left')),env,depth+1)
        if n.type=='macro_invocation':
            m=re.fullmatch(r'(seq|set)!\s*[\[\{](.+)[\]\}]',code)
            if m:
                elem=self.infer(split_types(m[2])[0],env,depth+1)
                return ('Seq' if m[1]=='seq' else 'Set')+'<'+elem+'>' if elem else ''
        if n.type=='call_expression':
            callee=p.arg(n,'function')
            args=list(p.arg(n,'arguments').named_children)
            if callee.type=='field_expression':
                owner=self.infer(fs.text(p.arg(callee,'value')),env,depth+1)
                head=fs.text(p.arg(callee,'field'))
                if head=='map' and args:
                    fn=self.infer(fs.text(args[-1]),env,depth+1)
                    if '->' in fn and type_parts(owner)[0] in ('Seq','Set'):
                        return type_parts(owner)[0]+'<'+fn.split('->')[-1].strip()+'>'
                ds=[d for d in self.cat.byname.get(head,()) if not d.library and type_parts(d.owner)[0]==type_parts(owner)[0]]
                if len(ds)==1:
                    return ds[0].result
            else:
                fn=env.get(fs.text(callee),'')
                if '->' in fn:
                    return fn.split('->')[-1].strip()
                ds=[d for d in self.cat.byname.get(fs.text(callee),()) if d.mode=='spec' and not d.library]
                if len(ds)==1:
                    return ds[0].result
        return ''

    def slice(self,space,factor):
        live=sr.words(factor['goal']+' '+' '.join(factor['guards']))
        result=[]
        if space['returns'] in live:
            returns=list(dict.fromkeys(v for _,v in space['exits'] if v))
            if returns:
                result.append(space['returns']+' at exit = '+' or '.join(returns))
                live.update(sr.words(' '.join(returns)))
        for k,v in reversed(list(self.locals.items())):
            if k in live:
                result.append(k+' := '+v);live.update(sr.words(v))
        for k,(ty,v) in self.constants.items():
            if k in live:
                result.append(k+': '+ty+' = '+v)
        return [x for x in result if len(x)<=590][:4]


def new_factor(parent,goal,bind=None,guard=None):
    fct=dict(goal=goal,bind={**parent['bind'],**(bind or {})},guards=parent['guards']+([guard] if guard else []),
             axes=parent['axes'],calls=parent['calls'],defs=parent['defs'])
    fct['trigger']=f.trigger(fct)
    return fct


def observe(types,space,fac,fresh):
    goal=fs.node(fac['goal'])
    if goal is None:
        return [],[]
    parent=fac
    sides=p.binary(goal,'==') or p.binary(goal,'=~=') or p.binary(goal,'===')
    if sides:
        a,b=map(fs.text,sides)
    else:
        neq=p.binary(goal,'!=')
        if not neq:
            return [],[]
        # Select a disequality premise on the operands of this relation. The original requires remain available.
        candidates=[]
        for known in space['pre']+fac['guards']:
            n=fs.node(known)
            pair=p.binary(n,'!=') if n is not None else None
            if pair:
                l,r=map(fs.text,pair)
                if {l,r}<=sr.words(fac['goal']):
                    candidates.append((l,r))
        if not candidates:
            return [],[]
        a,b=candidates[0]
        parent=new_factor(fac,'('+a+') == ('+b+')',guard='('+fs.text(neq[0])+') == ('+fs.text(neq[1])+')')
    env={**space['params'],**fac['bind']}
    if space['returns']:
        env[space['returns']]=types.t.result
    ty=types.infer(a,env) or types.infer(b,env)
    nodes=[];bridges=[]
    def descend(a,b,ty,depth):
        l,r='('+a+')','('+b+')'
        head,args=type_parts(ty)
        if head=='Seq' and args:
            nodes.append(new_factor(parent,l+'.len() == '+r+'.len()'))
            i=fresh()
            nodes.append(new_factor(parent,l+'['+i+'] == '+r+'['+i+']',{i:'int'},'0 <= '+i+' < '+l+'.len()'))
            bridges.append(new_factor(parent,l+' =~= '+r))
        elif head in ('Map','Set') and args:
            k=fresh();binder={k:args[0]}
            ld=l+('.dom()' if head=='Map' else '')+'.contains('+k+')'
            rd=r+('.dom()' if head=='Map' else '')+'.contains('+k+')'
            nodes.extend([new_factor(parent,rd,binder,ld),new_factor(parent,ld,binder,rd)])
            if head=='Map':
                nodes.append(new_factor(parent,l+'['+k+'] == '+r+'['+k+']',binder,ld))
            bridges.append(new_factor(parent,l+' =~= '+r))
        elif depth<2 and 0<len(types.members(ty))<=5:
            for field,typ in types.members(ty):
                descend(l+'.'+field,r+'.'+field,typ,depth+1)
        else:
            nodes.append(new_factor(parent,l+' == '+r))
    descend(a,b,ty,0)
    if len(nodes)==1 and not bridges and parent is fac:
        return [],[]
    if parent is not fac:
        bridges.append(parent)
    return nodes[:8],bridges


def relevance(fact,parent,pre):
    expr=fact['goal']
    overlap=f.words(expr)&f.words(parent['goal'])
    context=f.words(expr)&f.words(' '.join(pre+parent['guards']))
    return (len(overlap)+len(context),len(fact['bind']),-len(expr))


def build(cat,t,space,plans_by_index):
    types=Types(cat,t)
    focus=fs.Focus(cat,t)
    focus.used.update(sr.words(' '.join(space['pre']+[a['goal'] for a in space['factors']])))
    items=[];parents=[]
    def enqueue(fac,role,i):
        key=f.wrap(fac)
        for n,item in enumerate(items):
            if item['key']==key:
                return n
        if len(items)>=18:
            return None
        fac['slice']=types.slice(space,fac)
        fac['calls'],fac['defs']=f.context(cat,t,fac,space['pre'])
        # Derived premises are shown at the same binding depth as this one local question.
        known=[]
        for q in space['pre'][:5]:
            for row in local.records(focus.shape(q),{},[],[]):
                if len(row['goal'])<=300 and (row['bind'] or row['guards']):
                    known.append(row)
        chosen=sorted(known,key=lambda r:-relevance(r,fac,space['pre'])[0])[:3]
        fac['givens']=[('forall '+', '.join(k+':'+v for k,v in r['bind'].items())+'. ' if r['bind'] else '')+
                       (f.conjunction(r['guards'])+' ==> ' if r['guards'] else '')+r['goal'] for r in chosen]
        items.append(dict(key=key,role=role,parent=i,fac=fac))
        return len(items)-1
    for i,fac in enumerate(space['factors']):
        proposals=plans_by_index.get(i,{}).get('plans',[])
        distinct={}
        for plan in proposals:
            for child in plan['facts']:
                cf=kernel.cut_factor(fac,child)
                cf.update(calls=fac['calls'],defs=fac['defs'])
                if f.wrap(cf)!=f.wrap(fac):
                    distinct[f.wrap(cf)]=cf
        cut_ids=[]
        for cf in sorted(distinct.values(),key=lambda r:relevance(r,fac,space['pre']),reverse=True)[:2]:
            idx=enqueue(cf,'cut',i)
            if idx is not None:
                cut_ids.append(idx)
        obs,bridges=observe(types,space,fac,focus.fresh)
        ids=[]
        for a in obs:
            idx=enqueue(a,'observation',i)
            if idx is not None:
                ids.append(idx)
        root=enqueue(fac,'root',i)
        if root is not None:
            parents.append(dict(root=root,cut_ids=cut_ids,observation_ids=ids,bridges=bridges,plans=proposals))
    return dict(space=space,items=items,parents=parents)


def question(graph,item):
    fac=item['fac'];s=graph['space']
    basic=f.question(s,fac)
    if not basic:
        return None
    lines=basic.splitlines()
    # Keep inherited logical or executable evidence ahead of the optional library menu.
    menu=next((i for i,v in enumerate(lines) if re.match('L[0-9]+ ',v)),len(lines))
    local=lines[:menu]
    for source in [*fac['slice'],*fac['givens']]:
        l='In scope '+source
        if sum(map(len,local))+len(l)<2750:
            local.append(l)
    for line in lines[menu:]:
        if sum(map(len,local))+len(line)<3150:
            local.append(line)
    return '\n'.join(local)
