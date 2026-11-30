"""Enumerate triangulations using diagonal flips and an isomorphism test."""
from pathlib import Path
from collections import defaultdict
import sys, warnings
import networkx as nx

p=Path(__file__).resolve().parent
def generate(n):
    g=nx.complete_graph(4)
    for v in range(4,n):
        g.add_edges_from([(0,v),(1,v),(v-1,v)])
    result=[g]
    seen=defaultdict(list)
    def fingerprint(t):
        return tuple(sorted((t.degree[i],tuple(sorted(t.degree[j] for j in t[i]))) for i in t))
    seen[fingerprint(g)].append(g)
    for t in result:
        ok,emb=nx.check_planarity(t)
        assert ok
        for a,b in list(t.edges()):
            x=emb.traverse_face(a,b)[2]; y=emb.traverse_face(b,a)[2]
            if x==y or t.has_edge(x,y):continue
            u=t.copy()
            u.remove_edge(a,b);u.add_edge(x,y)
            bucket=seen[fingerprint(u)]
            if any(nx.is_isomorphic(u,v) for v in bucket):continue
            bucket.append(u);result.append(u)
    assert len(result)=={8:14,9:50,10:233,11:1249}[n]
    (p/f'tri{n}.g6').write_bytes(b''.join(nx.to_graph6_bytes(t,header=False) for t in result))
    print(n,len(result),flush=True)
if __name__=='__main__':
    for arg in sys.argv[1:]:generate(int(arg))

