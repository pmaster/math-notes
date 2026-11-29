"""Exact certificates for Hardin's square-entry arrays. Runs on Python 3.8+."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt

# n = 2k or n = 2k+1, k >= 1. Coefficients multiply (1, 2^k, 4^k, 8^k).
CASES = {
    26: (1, (-6, -28, 18, 4), (-6, -42, 38, 12)),
    29: (12, (Fraction(-1,3),Fraction(-7,3),Fraction(4,3),Fraction(1,3)),
             (Fraction(-1,3),Fraction(-7,2),Fraction(17,6),1)),
    30: (16, (-3, 0, 1, Fraction(1,4)), (-3, 0, 2, Fraction(3,4))),
}
BASES = (1, 2, 4, 8)


def graph(target):
    squares = frozenset(i*i for i in range(isqrt(target)+1))
    start = (squares, squares)
    pending = [start]
    edges = {}
    while pending:
        state = pending.pop()
        if state in edges:
            continue
        nxt = Counter()
        for s in range(target+1):
            a = frozenset(s - x for x in state[0] if s-x in squares)
            b = frozenset(target-s-x for x in state[1] if target-s-x in squares)
            if a and b:
                nxt[a,b] += 1
                pending.append((a,b))
        edges[state] = nxt
    return start, edges


def border_count(n, target):
    squares = range(isqrt(target)+1)
    values = {i*i for i in squares}
    count = 0
    for border in product(values, repeat=2*n-1):
        grid = [list(border[:n])] + [[border[n-1+i]]+[0]*(n-1) for i in range(1,n)]
        valid=True
        for i in range(1,n):
            for j in range(1,n):
                x=target-grid[i-1][j-1]-grid[i-1][j]-grid[i][j-1]
                if x not in values:
                    valid=False
                    break
                grid[i][j]=x
            if not valid:
                break
        count += valid
    return count


def counts(start, edges):
    vec = {start: 1}
    n=1
    while True:
        yield sum(paths * len(s[0])**((n+1)//2) * len(s[1])**(n//2)
                  for s, paths in vec.items())
        nxt=Counter()
        for s,paths in vec.items():
            for t,mult in edges[s].items():
                nxt[t] += paths*mult
        n+=1
        vec=nxt


def run():
    for target,(divisor,even,odd) in CASES.items():
        start,edges=graph(target)
        sizes={(len(a),len(b)) for a,b in edges if (a,b)!=start}
        assert all(start not in row for row in edges.values())
        # For each final size pair, both parity subsequences are matrix
        # coefficients of (ab) T^2, where T has one row per live state.
        # The proposed expression adds a four-dimensional diagonal matrix.
        dimension=len(edges)*len(sizes)+len(BASES)
        seq=counts(start,edges)
        next(seq)
        terms=[]
        for k in range(1,dimension+1):
            for form in (even,odd):
                val=next(seq)
                if len(terms)<8:terms.append(val)
                assert val==divisor*sum(a*r**k for a,r in zip(form,BASES)), (target,k)
        assert [border_count(n,target) for n in (2,3,4)]==terms[:3]
        print(target, len(edges),len(sizes),dimension,terms[:4])


if __name__=='__main__':
    run()


