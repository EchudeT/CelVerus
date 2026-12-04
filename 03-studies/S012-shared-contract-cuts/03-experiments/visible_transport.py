"""Intersect the proposed contract path with the caller's lexical access at every module boundary."""
from collections import defaultdict
import re

import contract_transport as search

programs=search.programs


def access_scope(parent,visibility):
    if visibility in ('pub','pub(crate)','pub(incrate)'):
        return ()
    if visibility in ('','pub(self)','pub(inself)'):
        return parent
    if visibility in ('pub(super)','pub(insuper)'):
        return parent[:-1]
    match=re.fullmatch(r'pub\(incrate::(\w+(?:::\w+)*)\)',visibility)
    if match:
        return tuple(match[1].split('::'))
    return None


class Catalog:
    def __init__(self,cat):
        self.original=cat
        self.scopes=defaultdict(set)
        parser=search.p.rep.syntax()
        def visit(node,parent):
            if node.type in ('function_item','impl_item','trait_item','block','token_tree'):
                return
            if node.type=='mod_item':
                name=search.fs.text(search.p.arg(node,'name'))
                vis=next((c for c in node.named_children if c.type=='visibility_modifier'),None)
                scope=access_scope(parent,'' if vis is None else ''.join(search.fs.text(vis).split()))
                parent=(*parent,name)
                self.scopes[parent].add(scope)
            for child in node.named_children:
                visit(child,parent)
        for file,raw in cat.modules.items():
            visit(parser.parse(raw).root_node,search.w.modname(file))

    def __getattr__(self,key):
        return getattr(self.original,key)

    def call_owner(self,decl,target):
        path=self.original.call_owner(decl,target)
        if not path or not path.startswith('crate::') or decl.library:
            return path
        for length in range(1,len(decl.module)+1):
            restrictions=self.scopes.get(decl.module[:length],set())
            if len(restrictions)==1:
                required=next(iter(restrictions))
                if required is not None and target.module[:len(required)]!=required:
                    return None
        return path


def build(cat,target):
    if not isinstance(cat,Catalog):
        cat=Catalog(cat)
    return search.build(cat,target)
