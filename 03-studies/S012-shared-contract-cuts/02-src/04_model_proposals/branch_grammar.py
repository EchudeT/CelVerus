"""Project-supported adjacency grammar for ordered Verus proof trees."""
from collections import Counter,defaultdict
from functools import lru_cache
from math import ceil

import proof_shapes as sh

ARITY={"let":0,"call":0,"assert":0,"solver":0,"by":1,"forall":1,"if":1,"ifelse":2}
ROOT=("root",0)
START="^"
STOP="$"


def edges(forest,context=ROOT):
    prev=START
    for node in forest:
        op=node[0]
        yield context,prev,op
        for i,b in enumerate(node[1:]):
            yield from edges(b,(op,i))
        prev=op
    yield context,prev,STOP


class Grammar:
    def __init__(self,rows):
        support=defaultdict(set)
        lengths=[]
        for family,forest in rows:
            if forest and sh.supported(forest):
                lengths.append(sh.size(forest))
            for context,previous,nxt in set(edges(forest)):
                if "?" not in (previous,nxt):
                    support[context,previous,nxt].add(family)
        self.edges={edge for edge,projects in support.items() if len(projects)>=2}
        sizes=sorted(lengths)
        self.bound=sizes[ceil(.9*len(sizes))-1] if sizes else 0
        self.next=defaultdict(list)
        for ctx,prev,nxt in sorted(self.edges):
            self.next[ctx,prev].append(nxt)

    def accepts(self,forest):
        return bool(forest and sh.supported(forest) and sh.size(forest)<=self.bound
                    and all(edge in self.edges for edge in edges(forest)))

    def counts(self,bound):
        """Count all shapes of each exact size via finite convolution. Bounded enumeration uses the same splits."""
        @lru_cache(None)
        def count(ctx,prev,n):
            if n==0:
                return int(STOP in self.next[ctx,prev])
            total=0
            for op in self.next[ctx,prev]:
                if op==STOP:
                    continue
                factors=[((op,i),START) for i in range(ARITY[op])]+[(ctx,op)]
                coeff=[1]+[0]*(n-1)
                for c,last in factors:
                    coeff=[sum(coeff[j-k]*count(c,last,k) for k in range(j+1)) for j in range(n)]
                total+=coeff[-1]
            return total
        return [count(ROOT,START,n) for n in range(bound+1)]
