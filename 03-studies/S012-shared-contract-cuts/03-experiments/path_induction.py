"""Compile a path induction invariant from contract Horn clauses and a client's adjacency."""
import ast
from collections import defaultdict, namedtuple
from itertools import product
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

from study_runtime import STUDY, rep, txt

RUN = STUDY/'04-results/20261119-005'
OUT = RUN/'01-outputs'
VOSTD = rep.VENDOR/'vostd-kverus'
SRC = VOSTD/'lock-protocol-rcu'
EXE = VOSTD/'tools/verus/source/target-verus/release/verus.exe'
INDEX = rep.STUDY/'01-cases/cortenmm-source-inventory.json'
Item = namedtuple('Item','file node owner name')
Horn = namedtuple('Horn','method params pre post bound')


def save(name,value):
    rep.dump(OUT/name,value)


def plain(text):
    return ' '.join(text.split())


def arg(node,field):
    return node.child_by_field_name(field)


def header(item):
    return item.node.text[:arg(item.node,'body').start_byte-item.node.start_byte].decode().strip()


def params(n):
    return [(txt(arg(c,'pattern')),txt(arg(c,'type'))) for c in n.named_children if c.type=='parameter']


def inventory():
    frozen=json.loads(INDEX.read_text(encoding='utf-8'))['candidates']
    deps=rep.STUDY/'04-results/20261116-001/00-logs/setup/cortenmm-active.d'
    files=set(re.findall(r'lock-protocol-rcu/(src[^\s:]*?\.rs)',deps.read_text(encoding='utf-8').splitlines()[0].replace('\\','/')))
    items=[]
    for f in sorted(files):
        root=rep.syntax().parse((SRC/f).read_bytes()).root_node
        for n in rep.walk(root):
            if n.type!='function_item' or arg(n,'body') is None:
                continue
            parent=n.parent
            while parent and parent.type not in ('impl_item','trait_item'):
                parent=parent.parent
            owner=txt(arg(parent,'type')) if parent and parent.type=='impl_item' else ''
            items.append(Item(f,n,owner,txt(arg(n,'name'))))
    return frozen,items


def clause(n,kind):
    q=next((c for c in n.named_children if c.type=='fn_qualifier'),None)
    return next((c.named_children for c in q.named_children if c.type==kind+'_clause'),[]) if q else []


def unwrap(n):
    while n is not None and n.type in ('parenthesized_expression','attribute_expression'):
        n=n.named_children[-1]
    return n


def call(n):
    n=unwrap(n)
    if not n or n.type!='call_expression':
        return '',[]
    return txt(arg(n,'function')),[c for c in arg(n,'arguments').named_children if c.type not in ('line_comment','block_comment')]


def binary(n,token):
    n=unwrap(n)
    if n is not None and n.type=='binary_expression' and token in [c.type for c in n.children]:
        return unwrap(arg(n,'left')),unwrap(arg(n,'right'))
    return None


def quant(c):
    if c.type=='quantifier_expression' and c.text.startswith(b'forall'):
        sides=binary(arg(c,'body'),'==>')
        if sides:
            return params(next(x for x in c.named_children if x.type=='closure_parameters')),*sides


def targets(frozen,items,*,save_audit=True):
    by_pos={(v.file,v.name,v.node.start_point.row+1):v for v in items}
    relations=defaultdict(list)
    for decl in items:
        args=params(arg(decl.node,'parameters'))
        ret=arg(decl.node,'return_type')
        if decl.owner and len(args)==2 and args[0][1]==args[1][1] and ret and txt(ret)=='bool':
            head=decl.node.text[:arg(decl.node,'body').start_byte-decl.node.start_byte]
            if re.search(rb'\bspec\s+fn\b',head):
                relations[decl.owner+'::'+decl.name].append(decl)
    hits=[]
    audit=[]
    for row in frozen:
        state='inactive' if not row['active'] else 'outside quantified family'
        if row['active'] and not row['external_body']:
            item=by_pos.get((row['file'],row['name'],row['line']))
            if item:
                goals=clause(item.node,'ensures')
                shape=quant(goals[0]) if len(goals)==1 else None
                if shape:
                    relation,operands=call(shape[2])
                    if len(operands)==2 and len(relations[relation])==1:
                        try:
                            descriptor=client(item,items)
                        except (StopIteration,ValueError):
                            descriptor=None
                        if descriptor and descriptor['edges']:
                            hits.append(item)
                            state='target'
        audit.append(dict(file=row['file'],name=row['name'],state=state))
    if save_audit:
        save('cohort.json',audit)
    return sorted(hits,key=lambda v:bool(v.owner))


def atom(n,names):
    path,args=call(n)
    if not path.startswith('Self::') or len(args) not in (1,2) or any(txt(x) not in names for x in args):
        return None
    return (path[6:],*(txt(x) for x in args))


def library(items,owner,goal):
    group=[it for it in items if it.owner==owner]
    interface=next(it for it in group if it.name==goal)
    sort=params(arg(interface.node,'parameters'))[0][1]
    unary={call(e)[0][6:] for e in clause(interface.node,'recommends') if call(e)[0].startswith('Self::') and len(call(e)[1])==1}
    preds=set()
    rules=[]
    for it in group:
        n=it.node
        header=n.text[:arg(n,'body').start_byte-n.start_byte].decode()
        pp=params(arg(n,'parameters'))
        if not re.search(r'\bpub\s+(?:broadcast\s+)?proof fn',header) or not 1<=len(pp)<=3 or any(k!=sort for _,k in pp) or arg(n,'type_parameters'):
            continue
        keys=[v for v,k in pp]
        inputs=[atom(e,keys) for e in clause(n,'requires')]
        if None in inputs:
            continue
        for e in clause(n,'ensures'):
            eq=binary(e,'<==>')
            if eq:
                a,b=(atom(x,keys) for x in eq)
                if a and b:
                    rules.extend([Horn(it.name,keys,[*inputs,a],b,None),Horn(it.name,keys,[*inputs,b],a,None)])
            elif (a:=atom(e,keys)):
                rules.append(Horn(it.name,keys,inputs,a,None))
    for h in rules:
        preds.update(f[0] for f in [*h.pre,h.post] if len(f)==3)
    return unary,sorted(preds),rules


def closed_facts(horns,assumptions,values):
    # A new predecessor (or cheaper predecessor proof) wakes only indexed ground clauses.
    from collections import deque
    db={f:() for f in assumptions}
    watchers=defaultdict(list)
    grounded=[]
    todo=deque()
    for h in horns:
        for bind in product(values,repeat=len(h.params)):
            env=dict(zip(h.params,bind))
            inst=lambda f:(f[0],*(env[n] for n in f[1:]))
            inputs=tuple(inst(f) for f in h.pre)
            k=len(grounded)
            grounded.append((inputs,inst(h.post),(h.method,*bind)))
            for f in inputs:
                watchers[f].append(k)
            if all(f in db for f in inputs):
                todo.append(k)
    while todo:
        inputs,out,action=grounded[todo.popleft()]
        if any(i not in db for i in inputs):
            continue
        proof=tuple(dict.fromkeys([a for f in inputs for a in db[f]]+[action]))
        old=db.get(out)
        if old is None or (len(proof),proof)<(len(old),old):
            db[out]=proof
            todo.extend(watchers.get(out,()))
    return db


def schemas(horns,preds,domains,goal,edge):
    results=[]
    for invariant in preds:
        for swapped in (False,True):
            def inv(a,b):
                return (invariant,b,a) if swapped else (invariant,a,b)
            def prove(values,pre,post):
                facts={*pre,*[(d,v) for d in domains for v in values]}
                return closed_facts(horns,facts,values).get(post)
            base=prove(['r'],[],inv('r','r'))
            if base is None:
                continue
            step=prove(['r','p','c'],[inv('r','p'),(edge,'p','c')],inv('r','c'))
            if step is None:
                continue
            end=prove(['r','c'],[inv('r','c')],(goal,'r','c'))
            if end is not None:
                results.append(dict(invariant=invariant,swap=swapped,base=base,step=step,end=end))
    return results


def replace(text,k,v):
    return re.sub(r'(?<![\w.])'+re.escape(k)+r'\b',lambda _:v,text)


def offset(text,var):
    try:
        tree=ast.parse(text.strip(),mode='eval').body
    except SyntaxError:
        return None
    def val(e):
        if isinstance(e,ast.Constant) and type(e.value) is int:
            return 0,e.value
        if isinstance(e,ast.Name) and e.id==var:
            return 1,0
        if isinstance(e,ast.BinOp) and isinstance(e.op,(ast.Add,ast.Sub)):
            a,b=val(e.left),val(e.right)
            if a and b:
                sign=1 if isinstance(e.op,ast.Add) else -1
                return a[0]+sign*b[0],a[1]+sign*b[1]
    found=val(tree)
    return found[1] if found and found[0]==1 else None


def normal_projection(text,var):
    text=re.sub(r'#\s*\[\s*trigger\s*\]','',text)
    text=re.sub(r'\s+','',text)
    matches=[m for m in re.finditer(r'\[([^\[\]]+)\]',text) if offset(m[1],var) is not None]
    if len(matches)==1:
        m=matches[0]
        return text[:m.start()]+'[#]'+text[m.end():],offset(m[1],var)


def dependencies(item,items):
    local={it.name:it for it in items if it.file==item.file and it.owner==item.owner and 'open spec fn' in it.node.text[:arg(it.node,'body').start_byte-it.node.start_byte].decode()}
    queue=[(e,0) for e in clause(item.node,'requires')]
    seen=set()
    found=[]
    while queue:
        n,depth=queue.pop(0)
        for c in rep.walk(n):
            path,_=call(c)
            name=path.removeprefix('self.')
            if name in local and name not in seen and depth<3:
                seen.add(name)
                block=arg(local[name].node,'body')
                found.append((name,block))
                queue.append((block,depth+1))
    return found,local


def client(it,items):
    qvars,guard,right=quant(clause(it.node,'ensures')[0])
    path,ab=call(right)
    root,tip=map(lambda n:plain(txt(n)),ab)
    var,typ=next((v,k) for v,k in qvars if re.search(r'\b'+v+r'\b',tip) and not re.search(r'\b'+v+r'\b',root))
    anchor=next(plain(txt(c)) for c in rep.walk(ab[0]) if replace(tip,var,plain(txt(c)))==root)
    cond=plain(txt(guard))
    ranks=re.split(r'\s*<=?\s*',cond)
    direction=1 if ranks.index(anchor)<ranks.index(var) else -1
    defs,local=dependencies(it,items)
    expanded=tip
    # Inline a pure unary receiver projection, leaving the remaining accessor chain intact.
    for n in rep.walk(ab[1]):
        fn,args=call(n)
        short=fn.removeprefix('self.')
        if short not in local or len(args)!=1:
            continue
        d=local[short].node
        pp=params(arg(d,'parameters'))
        raw=txt(arg(d,'body'))[1:-1].strip()
        if len(pp)==1 and not re.search(r';|\blet\b|\{',raw):
            expanded=expanded.replace(plain(txt(n)),replace(raw,pp[0][0],'('+plain(txt(args[0]))+')'))
    projection=normal_projection(expanded,var)
    if not projection:
        raise ValueError('unsupported endpoint projection')
    edges=set()
    provenance=[]
    for name,block in defs:
        for n in rep.walk(block):
            if n.type!='quantifier_expression':
                continue
            bs=params(next(c for c in n.named_children if c.type=='closure_parameters'))
            if len(bs)!=1:
                continue
            i=bs[0][0]
            aliases={txt(arg(d,'pattern')):txt(arg(d,'value')) for d in rep.walk(n) if d.type=='let_declaration' and arg(d,'value')}
            for c in rep.walk(n):
                head,terms=call(c)
                if '::' not in head or len(terms)!=2:
                    continue
                pair=[normal_projection(aliases.get(txt(x),txt(x)),i) for x in terms]
                if all(v and v[0]==projection[0] for v in pair):
                    delta=pair[1][1]-pair[0][1]
                    if delta==direction:
                        edges.add(head)
                        provenance.append(dict(definition=name,edge=head,offsets=[v[1] for v in pair]))
    return dict(file=it.file,name=it.name,path=path,root=root,tip=tip,var=var,type=typ,anchor=anchor,
                direction=direction,guard=cond,binders=qvars,params=txt(arg(it.node,'parameters'))[1:-1],
                inputs=params(arg(it.node,'parameters')),receiver=bool(it.owner),req=[plain(txt(n)) for n in clause(it.node,'requires')],
                projection=projection,edges=sorted(edges),definitions=[n for n,_ in defs],evidence=provenance)


def compile_client(c,s,domains,edge):
    v,t=c['var'],c['type']
    anchor,tip,root=c['anchor'],c['tip'],c['root']
    owner=c['path'].split('::')[0]
    pos=f'({v} {"-" if c["direction"]==1 else "+"} 1)'
    pred=pos if t=='int' else f'({pos} as {t})'
    before=replace(tip,v,pred)
    roles={'r':root,'p':before,'c':tip}
    def callsite(seq):
        return '\n'.join(owner+'::'+a[0]+'('+', '.join(roles[x] for x in a[1:])+');' for a in seq)
    def inv(r,y):
        args=[y,r] if s['swap'] else [r,y]
        return owner+'::'+s['invariant']+'('+', '.join(args)+')'
    helper='i036_induct_'+c['name']
    bound=', '.join(f'{name}: {typ}' for name,typ in c['binders'])
    actual=[x for x,_ in c['inputs']]+[x for x,_ in c['binders']]
    qualifier='self.' if c['receiver'] else ''
    recurse=qualifier+helper+'('+', '.join(pred if x==v else x for x in actual)+');'
    needs=', '.join([*c['req'],c['guard']])
    measure=f'({v} as int) - ({anchor} as int)' if c['direction']==1 else f'({anchor} as int) - ({v} as int)'
    def domain(vals):
        return '\n'.join('assert('+owner+'::'+d+'('+term+'));' for term in dict.fromkeys(vals) for d in sorted(domains))
    aux=f'proof fn {helper}({c["params"]}, {bound})\nrequires {needs},\nensures {inv(root,tip)},\ndecreases {measure},\n'+'{\n'
    aux+=domain([root,tip])+f'\nif {v} == {anchor} '+'{\n'+callsite(s['base'])+'\n} else {\n'
    aux+=recurse+'\n'+domain([before])+'\nassert('+edge+'('+before+', '+tip+'));\n'+callsite(s['step'])+'\n}\n}'
    conclusion=c['path']+'('+root+', '+tip+')'
    body='{\nassert forall|'+bound+'| '+c['guard']+' implies #[trigger] '+conclusion+' by {\n'
    body+=qualifier+helper+'('+', '.join(actual)+');\n'+domain([root,tip])+'\n'+callsite(s['end'])+'\n};\n}'
    return body,aux


def install(work,targets,edits):
    for f in {it.file for it in targets}:
        raw=(SRC/f).read_bytes()
        for it in sorted((v for v in targets if v.file==f),key=lambda x:-x.node.start_byte):
            b=arg(it.node,'body')
            patch,helper=edits.get(it.file,('{}',''))
            raw=raw[:b.start_byte]+patch.encode()+b'\n'+helper.encode()+b'\n'+raw[b.end_byte:]
        (work/f).write_bytes(raw)


def verify(work,module=None,function=None,*,timeout=300,bundle=None,threads=3):
    env=dict(os.environ,RUSTUP_HOME=str(rep.VENDOR/'rustup'),RUSTUP_TOOLCHAIN='1.91.0')
    lib=VOSTD/'target'
    cmd=[str(EXE),'--crate-name','lock_protocol_rcu','--crate-type','lib','--edition=2021','--num-threads',str(threads),
         '--multiple-errors','6','--error-format=json','--import',f'vstd_extra={lib}/vstd_extra.verusdata',
         '--extern',f'vstd_extra={lib}/libvstd_extra.rlib']
    if bundle is not None:
        sysroot = rep.VENDOR/'rustup/toolchains/1.91.0-x86_64-pc-windows-msvc'
        cmd[:1] = [str(bundle/'rust_verify.exe'), '--sysroot', str(sysroot)]
        env.update(VERUS_ROOT=str(bundle), VERUS_Z3_PATH=str(bundle/'z3.exe'),
                   PATH=str(sysroot/'bin')+os.pathsep+env['PATH'])
    if module:
        mod=module.removeprefix('src/').removesuffix('.rs').removesuffix('/mod').replace('/','::')
        cmd+=['--verify-only-module',mod]
    if function:
        cmd+=['--verify-function','*'+function]
    cmd+=['src/lib.rs']
    start=time.monotonic()
    p=subprocess.run(cmd,cwd=work,env=env,capture_output=True,timeout=timeout)
    errors=[]
    for line in p.stderr.splitlines():
        if not line.startswith(b'{'):
            continue
        d=json.loads(line)
        if d.get('level')=='error' and not d['message'].startswith('aborting'):
            errors.append(dict(message=d['message'],spans=[
                (s['file_name'],s['line_start'],[v['text'].strip() for v in s['text']])
                for s in d['spans'] if s['is_primary']]))
    output=p.stdout.decode(errors='replace').strip()
    m=re.search(r'(\d+) verified, (\d+) errors',output)
    return dict(verified=p.returncode==0 and m is not None and int(m[1])>0 and int(m[2])==0,
                summary=output,exit=p.returncode,errors=errors,seconds=round(time.monotonic()-start,2),
                raw_tool_error='\n'.join(line for line in p.stderr.decode(errors='replace').splitlines() if not line.startswith('{'))[:4000] if not errors and not m else None)


def main():
    frozen,items=inventory()
    clients=targets(frozen,items)
    if len(clients)!=2 or len({t.file for t in clients})!=2:
        raise ValueError('cohort drift')
    seed=client(clients[0],items)
    owner,goal=seed['path'].split('::')
    domains,preds,horns=library(items,owner,goal)
    edge,=seed['edges']
    rules=schemas(horns,preds,domains,goal,edge.split('::')[-1])
    save('frozen-rules.json',dict(seed=seed,head=goal,edge=edge,domain=sorted(domains),predicates=preds,
                                  horn=[h._asdict() for h in horns],rules=rules))
    passed=[]
    trials=[]
    with tempfile.TemporaryDirectory(dir=rep.WORKSPACE/'.cache') as td:
        work=Path(td)
        shutil.copytree(SRC/'src',work/'src')
        orig=verify(work)
        save('original.json',orig)
        if not orig['verified'] or '454 verified' not in orig['summary']:
            raise ValueError('original crate')
        install(work,clients,{})
        save('masked.json',verify(work))
        for i,rule in enumerate(rules):
            patch=compile_client(seed,rule,domains,edge)
            install(work,clients,{seed['file']:patch})
            result=verify(work,seed['file'])
            if result['verified']:
                passed.append(i)
            trials.append(dict(rule=i,patch=patch,verus=result))
        save('seed.json',trials)
        held=client(clients[1],items)
        local_rules=[]
        for bound in held['edges']:
            local_rules.extend(schemas(horns,preds,domains,goal,bound.split('::')[-1]))
        save('heldout-space.json',dict(client=held,identical_from_local=local_rules==rules,
                                       local_rules=local_rules,seed_verified=passed))
        outcomes=[]
        for i in passed:
            if edge not in held['edges']:
                continue
            patch=compile_client(held,rules[i],domains,edge)
            install(work,clients,{seed['file']:trials[i]['patch'],held['file']:patch})
            outcome=verify(work)
            outcomes.append(dict(rule=i,patch=patch,verus=outcome))
        save('joint.json',outcomes)
        print(json.dumps(dict(original=orig['summary'],seed=[v['verus']['summary'] for v in trials],
                              joint=[v['verus']['summary'] for v in outcomes],local_same=local_rules==rules)))


if __name__=='__main__':
    main()

