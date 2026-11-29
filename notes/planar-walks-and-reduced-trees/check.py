"""Literal walks compared with ordered lists of reduced subtrees by vertex count."""
from collections import Counter
from functools import cache


def walks(n):
    states = Counter({(0,0):1})
    for _ in range(n+1):
        nxt = Counter()
        for (x,y),count in states.items():
            for dx,dy in [(0,1),(1,0),(1,1),(-1,1),(1,-1)]:
                if (dx,dy)==(0,1) and y<x or (dx,dy)==(1,0) and y>x:
                    continue
                xx, yy = x+dx, y+dy
                if min(xx,yy)>=0 and xx<=n and n-xx <= n-_:
                    nxt[xx,yy] += count
        states = nxt
    return states[n,0]


@cache
def forest(vertices, roots):
    if roots == 0:
        return int(vertices == 0)
    return sum(subtree(v)*forest(vertices-v,roots-1)
               for v in range(1,vertices-roots+2))


@cache
def subtree(vertices):
    return int(vertices == 1)+sum(forest(vertices-1,k) for k in range(2,vertices))


def trees(n):
    return sum(forest(n+2,k) for k in range(3,n+3))


prefix = [0,1,1,4,8,22]
for n in range(19):
    assert walks(n) == trees(n)
    if n < len(prefix):
        assert trees(n) == prefix[n], (n,trees(n))
print("The independent walk and tree counts agree for every n from 0 to 18.")
