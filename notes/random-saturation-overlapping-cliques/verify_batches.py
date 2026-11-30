"""Verify the six-group construction on unequal batches, including a singleton tail."""
from collections import defaultdict
from itertools import combinations
import json
import random

def verify(r):
    rng = random.Random(1917)
    batch_sizes = (5, 4, 3)
    groups = []
    colors = []
    block = []
    fibers = {}
    original = []
    adj = []
    def vertex(g, c):
        i = len(adj)
        adj.append(set())
        colors.append(c)
        block.append(g)
        groups[g].append(i)
        return i
    def edge(x,y):
        assert x != y
        adj[x].add(y)
        adj[y].add(x)
    for b,size in enumerate(batch_sizes):
        for g in range(6*b,6*b+6):
            groups.append([])
            for f in range(size):
                for c in range(3):
                    fibers[g,f,c] = vertex(g,c)
            for i,x in enumerate(groups[g][:r]):
                for y in groups[g][i+1:]: edge(x,y)
        sources = defaultdict(list)
        for a,bg in combinations(range(6*b,6*b+6),2):
            shift=1 if (bg-a)%7 in (1,2,4) else -1
            for f in range(size):
                for c in range(3):
                    x=fibers[a,f,c]
                    y=fibers[bg,f,(c+shift)%3]
                    edge(x,y)
                    if a%2==0 and bg==a+1:
                        sources[a%6,3-colors[x]-colors[y]].append((x,y))
        original.append(sources)
    principal=len(groups)
    for c in [0,1,1,2,0]:
        groups.append([])
        vertex(len(groups)-1,c)
    for j,vertices in enumerate(groups):
        past = j//6 if j<principal else len(batch_sizes)
        for b in range(past):
            for pair in (0,2,4):
                for c in range(3):
                    options=original[b][pair,c].copy()
                    targets=[x for x in vertices if colors[x]==c]
                    rng.shuffle(options)
                    assert len(options)>=len(targets)
                    for x,(u,t) in zip(targets,options):
                        edge(x,u)
                        edge(x,t)
    for x in range(len(adj)):
        foreign=[y for y in adj[x] if block[x]!=block[y]]
        assert len({block[y] for y in foreign})==len(foreign)
        assert all(colors[x]!=colors[y] for y in foreign)
    tail_edges=local=external=0
    def witness(D,u,v,w,z,new):
        seq=[*D,u,v,w,z]
        assert len(set(seq))==r+3
        required=[*combinations(D,2),*((a,t) for a in D for t in (u,v)),(u,w),(v,w),(u,z),(w,z)]
        assert all(y in adj[x] or {x,y}==new for x,y in required)
    for y,x in combinations(range(len(adj)),2):
        if x in adj[y]:continue
        g=block[y]
        if g>=principal:
            tail_edges+=1
        elif g==block[x]:
            cores=groups[g][:r]
            assert x not in cores and y not in cores
            v=next(t for t in groups[g][r:] if t not in (x,y))
            witness(cores[:-1],y,v,cores[-1],x,{x,y})
            local+=1
        else:
            u,= (adj[x] & set(groups[g]))
            z=next(t for t in adj[x]&adj[u] if block[t] not in (g,block[x]))
            pool=(adj[u]&adj[y]) & set(groups[g])
            D=next(d for d in combinations(sorted(pool),r-1) if all(a in adj[b] for a,b in combinations(d,2)))
            witness(D,u,y,x,z,{x,y})
            external+=1
    return dict(clique_size=r,vertices=len(adj),base_edges=sum(map(len,adj))//2,
                verified_internal_closures=local,verified_external_closures=external,
                tail_pairs=tail_edges)

if __name__=='__main__':
    print(json.dumps([verify(r) for r in [4,5,6]],indent=2))
