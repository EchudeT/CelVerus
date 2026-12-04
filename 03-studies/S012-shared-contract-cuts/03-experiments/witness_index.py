"""Header-only Rust/Verus index and first-order term matcher with explicit binder boundaries."""
from collections import defaultdict
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
import re

import path_induction as p
from witness_native import inventory

def flat(n):
    return p.plain(p.txt(n)) if n is not None else ''


def modname(path):
    s=path.removeprefix('src/').removesuffix('.rs')
    return tuple(x for x in s.split('/') if x not in ('mod','lib','vstd'))


def without_generics(s):
    return re.sub(r'::<.*','',s)


@dataclass(eq=False)
class Decl:
    file:str
    module:tuple
    kind:str
    owner:str
    node:object
    name:str
    public:bool
    library:bool
    mode:str
    params:dict
    generics:dict
    line:int
    result:str
    @property
    def key(self):
        return '::'.join(x for x in (*self.module,self.owner,self.name) if x)


def definitions(root,file,raw,lib,traits):
    def visit(n,module,kind='',owner=''):
        if n.type in ('function_item','function_signature_item'):
            body=p.arg(n,'body')
            head=n.text[:body.start_byte-n.start_byte] if body else n.text
            mode=re.search(rb'\b(proof|spec)(?:\s*\(checked\))?\s+fn\b',head)
            name=flat(p.arg(n,'name'))
            if not name:
                return
            params=dict(p.params(p.arg(n,'parameters')))
            if any(x.type=='self_parameter' for x in p.arg(n,'parameters').named_children):
                params={'self':'Self',**params}
            gp=p.arg(n,'type_parameters')
            generics={flat(p.arg(x,'name')):flat(p.arg(x,'bounds')) for x in gp.named_children
                      if x.type=='type_parameter' and p.arg(x,'name')} if gp else {}
            ret=p.arg(n,'return_type')
            if ret is not None and ret.type=='named_return_type':
                ret=ret.named_children[-1]
            yield Decl(file,module,kind,owner,n,name,
                       any(c.type=='visibility_modifier' and flat(c) in ('pub','pub(crate)') for c in n.named_children),
                       lib,mode[1].decode() if mode else 'exec',params,generics,n.start_point.row+1,flat(ret))
            return
        if n.type in ('trait_item','impl_item'):
            owner=flat(p.arg(n,'name') if n.type=='trait_item' else p.arg(n,'type'))
            kind=n.type
            if kind=='trait_item':
                bounds=flat(p.arg(n,'bounds'))
                traits[owner].update(re.findall(r'\b[A-Za-z_]\w*\b',bounds))
        if n.type=='mod_item' and p.arg(n,'body'):
            module=(*module,flat(p.arg(n,'name')))
        # Skip executable expressions and raw macro token trees. The Verus
        # grammar exposes real declarations in verus! regions.
        if n.type in ('block','token_tree'):
            return
        for child in n.named_children:
            yield from visit(child,module,kind,owner)
    yield from visit(root,modname(file))


@lru_cache(maxsize=1)
def library_index(root):
    declarations = []
    modules = set()
    parser = p.rep.syntax()
    for path in sorted(root.rglob('*.rs')):
        file = path.relative_to(root).as_posix()
        raw = path.read_bytes()
        modules.update((*modname(file), match[1].decode()) for match in
                       re.finditer(rb'\bpub\s+mod\s+(\w+)\s*[;{]', raw))
        declarations.extend(definitions(parser.parse(raw).root_node, file, raw, True, defaultdict(set)))
    return declarations, modules


class Catalog:
    def __init__(self,repo,*,tasks=None):
        self.repo=repo
        self.tasks=inventory(repo) if tasks is None else tasks
        self.traits=defaultdict(set)
        self.decls=[]
        self.byname=defaultdict(list)
        self.modules={}
        self.library_modules=set()
        base=p.rep.SOURCE if repo=='mathspec' else p.SRC
        if repo=='mathspec':
            paths=sorted((base/'src').rglob('*.rs'))
            lib=p.rep.VERUS/'vstd'
        else:
            deps=p.rep.STUDY/'04-results/20261116-001/00-logs/setup/cortenmm-active.d'
            names=set(re.findall(r'lock-protocol-rcu/(src[^\s:]*?\.rs)',deps.read_text(encoding='utf-8').splitlines()[0].replace('\\','/')))
            paths=[base/name for name in sorted(names)]
            lib=p.EXE.parent/'vstd'
        self.vstd=lib
        parser=p.rep.syntax()
        for islib,parent,files in [(False,base,paths),(True,lib,sorted(lib.rglob('*.rs')))]:
            for path in files:
                file=path.relative_to(parent).as_posix()
                raw=path.read_bytes()
                if islib:
                    # External calls use only publicly declared module paths.
                    for mx in re.finditer(rb'\bpub\s+mod\s+(\w+)\s*[;{]',raw):
                        self.library_modules.add((*modname(file),mx[1].decode()))
                else:
                    self.modules[file]=raw
                for d in definitions(parser.parse(raw).root_node,file,raw,islib,self.traits if not islib else defaultdict(set)):
                    self.decls.append(d)
                    self.byname[d.name].append(d)
        self.finish_index()

    @classmethod
    def from_extracted(cls, raw, library):
        return cls.from_sources({'src/lib.rs': raw}, library, repo='extracted')

    @classmethod
    def from_sources(cls, modules, library=None, *, repo='crate'):
        """Index active crate sources under their crate-relative paths."""
        catalog = cls.__new__(cls)
        catalog.repo = repo
        catalog.tasks = []
        catalog.traits = defaultdict(set)
        catalog.vstd = library
        catalog.modules = dict(modules)
        lib_decls, catalog.library_modules = library_index(library) if library else ((), set())
        parser = p.rep.syntax()
        catalog.decls = [decl for file, raw in catalog.modules.items()
                         for decl in definitions(parser.parse(raw).root_node, file, raw, False, catalog.traits)]
        catalog.decls.extend(lib_decls)
        catalog.byname = defaultdict(list)
        for declaration in catalog.decls:
            catalog.byname[declaration.name].append(declaration)
        catalog.finish_index()
        return catalog

    def finish_index(self):
        self.target_by_pos={(d.file,d.line,d.name):d for d in self.decls if not d.library}
        self.alias={}
        # Transparent executable/specification forwarding e.g. size(level)
        # returns size_spec(level). Restrict to uniquely named project symbols.
        for name,defs in self.byname.items():
            local=[d for d in defs if not d.library]
            if len(local)!=1:
                continue
            d=local[0]
            vals=p.clause(d.node,'returns')
            if len(vals)!=1:
                continue
            dest,args=p.call(vals[0])
            dest=without_generics(dest)
            if dest and [flat(x) for x in args]==list(d.params) and len([z for z in self.byname.get(dest,[]) if not z.library])==1:
                self.alias[name]=dest
        self.rules=[d for d in self.decls if d.mode=='proof' and (not d.library or
                    (d.public and not d.kind and all(d.module[:i] in self.library_modules for i in range(1,len(d.module)+1))))]

    def trait_closure(self,names):
        todo=list(names)
        out=set()
        while todo:
            n=todo.pop()
            if n in out:
                continue
            out.add(n)
            todo.extend(self.traits.get(n,()))
        return out

    def call_owner(self,d,t):
        if d is t:
            return None
        if d.library:
            return 'vstd::'+'::'.join((*d.module,d.name))
        if d.kind=='trait_item':
            for ty,names in [('Self',[t.owner] if t.kind=='trait_item' else []),
                             *((v,re.findall(r'\w+',b)) for v,b in t.generics.items())]:
                if d.owner in self.trait_closure(names):
                    return ty+'::'+d.name
            return None
        if d.kind=='impl_item':
            if d.owner==t.owner and d.module==t.module:
                return 'Self::'+d.name
            if d.public and re.fullmatch(r'\w+',d.owner):
                return 'crate::'+'::'.join((*d.module,d.owner,d.name))
            return None
        if d.module==t.module:
            return d.name
        if t.module[:len(d.module)]==d.module or d.public:
            return 'crate::'+'::'.join((*d.module,d.name))
        return None


OPS={'==','!=','<==>','==>','&&','||','<=','>=','<','>','+','-','*','/','%','&','|','>>','<<','^','==~','==='}
LITERALS={'integer_literal','boolean_literal'}
QUANT={'quantifier_expression','closure_expression','choose_expression'}


def term(n,variables=(),alias=None):
    n=p.unwrap(n)
    if n is None:
        return ('?',)
    if n.type in ('identifier','self','scoped_identifier') or n.type in LITERALS:
        label=flat(n)
        return (('$'+label) if label in variables else label,)
    if n.type=='binary_expression':
        op=next((c.type for c in n.children if c.type in OPS),None)
        if op:
            return (op,term(p.arg(n,'left'),variables,alias),term(p.arg(n,'right'),variables,alias))
    if n.type=='unary_expression':
        return (n.children[0].type,term(n.named_children[-1],variables,alias))
    if n.type=='type_cast_expression':
        ty=flat(p.arg(n,'type'))
        child=term(p.arg(n,'value'),variables,alias)
        return ('as:'+ty,child)
    if n.type=='call_expression':
        fn=p.arg(n,'function')
        _,args=p.call(n)
        if fn.type=='field_expression':
            return ('.'+flat(p.arg(fn,'field')),term(p.arg(fn,'value'),variables,alias),
                    *(term(a,variables,alias) for a in args))
        name=without_generics(flat(fn))
        if alias:
            name=alias.get(name,name)
        return ('fn:'+name,*(term(a,variables,alias) for a in args))
    if n.type=='field_expression':
        return ('field:'+flat(p.arg(n,'field')),term(p.arg(n,'value'),variables,alias))
    if n.type=='index_expression' and len(n.named_children)==2:
        return ('[]',*(term(x,variables,alias) for x in n.named_children))
    # Opaque at binders, blocks, patterns and old-state boundaries. The
    # exact text can match as a whole, but supplies no escaping variables.
    return ('opaque:'+flat(n),)


def outer(n):
    if n.type!='quantifier_expression' or not n.text.startswith(b'forall'):
        return n,{}
    bind=next(c for c in n.named_children if c.type=='closure_parameters')
    return p.arg(n,'body'),dict(p.params(bind))


def walkterm(t):
    yield t
    if t[0] in ('fn:old','fn:final'):
        return
    for a in t[1:]:
        yield from walkterm(a)


def substitute(t,env):
    if t[0].startswith('$'):
        return env.get(t[0][1:],t)
    return (t[0],*(substitute(a,env) for a in t[1:]))


def unify(pattern,actual,env):
    if pattern[0].startswith('$'):
        k=pattern[0][1:]
        if k in env and env[k]!=actual:
            return False
        env[k]=actual
        return True
    return (pattern[0]==actual[0] and len(pattern)==len(actual)
            and all(unify(x,y,env) for x,y in zip(pattern[1:],actual[1:])))


@lru_cache(maxsize=50000)
def weight(t):
    return 1+sum(weight(x) for x in t[1:])


def show(t):
    op=t[0]
    if len(t)==1:
        return op.removeprefix('opaque:').removeprefix('fn:')+('()' if op.startswith('fn:') else '')
    args=[show(a) for a in t[1:]]
    if op in OPS and len(args)==2:
        return '('+args[0]+' '+op+' '+args[1]+')'
    if op.startswith('as:'):
        return '('+args[0]+' as '+op[3:]+')'
    if op.startswith('field:'):
        return args[0]+'.'+op[6:]
    if op.startswith('.'):
        return args[0]+op+'('+', '.join(args[1:])+')'
    if op=='[]':
        return args[0]+'['+args[1]+']'
    if op=='!' and len(args)==1:
        return '!('+args[0]+')'
    return op.removeprefix('fn:')+'('+', '.join(args)+')'
