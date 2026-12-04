"""Natural joins of finite, projected evidence tables. The reducer never discards a full answer."""
from collections import defaultdict
from itertools import combinations, islice


def projection(row, columns, keys):
    return tuple(row[columns.index(k)] for k in keys)


def supported(left,right):
    cols,rows=left
    other,other_rows=right
    keys=tuple(k for k in cols if k in other)
    valid={projection(r,other,keys) for r in other_rows}
    return cols,[r for r in rows if projection(r,cols,keys) in valid]


def tree(tables):
    # Kruskal on intersection size gives a join tree whenever the hypergraph is acyclic.
    parent=list(range(len(tables)))
    def root(i):
        while parent[i]!=i:
            i=parent[i]
        return i
    links=defaultdict(list)
    for i,j in sorted(combinations(range(len(tables)),2),
                      key=lambda e:-len(set(tables[e[0]][0])&set(tables[e[1]][0]))):
        ri,rj=root(i),root(j)
        if ri!=rj:
            parent[ri]=rj
            links[i].append(j);links[j].append(i)
    order=[(0,-1)] if tables else []
    for i,p in order:
        order.extend((j,i) for j in links[i] if j!=p)
    return order


def solutions(tables,cap=None):
    if not tables:
        yield {}
        return
    tables=[(tuple(cols),list(dict.fromkeys(rows))) for cols,rows in tables]
    order=tree(tables)
    for i,p in reversed(order[1:]):
        tables[p]=supported(tables[p],tables[i])
    for i,p in order[1:]:
        tables[i]=supported(tables[i],tables[p])
    indices=[]
    available=set()
    for i,_ in order:
        cols,rows=tables[i]
        keys=tuple(k for k in cols if k in available)
        table=defaultdict(list)
        for r in rows:table[projection(r,cols,keys)].append(r)
        indices.append((cols,keys,table))
        available.update(cols)
    def extend(level,env):
        if level==len(indices):
            yield env
            return
        cols,keys,table=indices[level]
        for row in table.get(tuple(env[k] for k in keys),()):
            yield from extend(level+1,{**env,**dict(zip(cols,row))})
    yield from islice(extend(0,{}),cap)
