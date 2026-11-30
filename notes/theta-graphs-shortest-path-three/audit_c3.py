"""Checks the two published expansions against each other and audits every group."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
import sys
from itertools import accumulate
from bisect import bisect_left, bisect_right
from math import prod


def comps(n, lo=2):
    if n == 0:
        yield ()
    for i in range(lo, n + 1):
        for tail in comps(n-i, lo):
            yield (i, *tail)


def theta_terms(I, a, b, c=3):
    pref = [0, *accumulate(I)]
    back = [0, *accumulate(I[::-1])]
    def pos(k): return pref[bisect_left(pref, k)] - k
    def neg(k): return k - back[bisect_right(back, k)-1]
    return (sum(pos(k) for k in range(1, b+1)) +
            sum(pos(k) for k in range(2, c+1)) -
            sum(neg(k) for k in range(1, b+c-1)))


def loc(I, B):
    total = 0
    for p, L in enumerate(I):
        if total + L >= B:
            return p, B-total, total+L-B
        total += L
    raise ValueError('bad bound')


def deltad(I, B):
    x=I[0]
    p,s,u=loc(I,B)
    if u>=x:
        delta = s*(u-x)
    else:
        remainder = x-u
        slots=[u]
        for v in I[p+1:]+I[:1]:
            slots.append(min(remainder,v))
            remainder-=slots[-1]
            if remainder==0:break
        assert remainder==0, (I,B,x,p,s,u)
        delta=sum(A*v for A,v in zip(accumulate(slots),slots[1:]))
    h=(2*x-5 if x>=3 else I[1]-1 if x==2 else 2*I[1]-3)
    return delta+h-u-(u+1 if s>=2 else 0)


def psi(I,B):
    p,s,u=loc(I,B)
    return I[:p+1][::-1]+I[p+1:]


def rev1(I,B):
    p,s,u=loc(I,B)
    return I[:1]+I[1:p+1][::-1]+I[p+1:]


def weight(I):
    return I[0]*prod(x-1 for x in I[1:])


def audit(a, b):
    n = a+b+2
    B = b+2
    def geometry(I):
        p, s, u = loc(I, B)
        x = I[0]
        v = u
        j = p+1
        ys = []
        while j < len(I) and v + I[j] < x:
            v += I[j]
            ys.append(I[j])
            j += 1
        return p, s, u, ys, x-v
    sums34, sums31 = Counter(), Counter()
    donors = defaultdict(set)
    columns = {}
    transferred = []
    for I in comps(n):
        key = tuple(sorted(I))
        value = deltad(I, B)
        sums34[key] += theta_terms(I, a, b)*weight(I)
        sums31[key] += value*weight(I)
        p,s,u = loc(I,B)
        x = I[0]
        dest = psi(I,B) if u >= x else I
        donors[dest].add(I)
        if dest == I:
            _, _, _, ys, t = geometry(I)
            if not ys and value < 0:
                transferred.append(I)
        columns[I] = value * Q(x, x-1)
    fibers = {}
    for I, actual in donors.items():
        p,s,u,ys,t = geometry(I)
        expected = {I}
        for j,y in enumerate(ys,1):
            end = p+j+1
            J = I[:end][::-1]+I[end:]
            expected.add(J)
            v_prev = u+sum(ys[:j-1])
            s_j = I[0]-v_prev-y
            bonus = (I[p+j-1] if y == 2 else 0)
            predicted = ((s_j-2)*v_prev-6 if s_j >= 2 else y-5) + bonus
            assert predicted == deltad(J,B), (I,J,predicted,deltad(J,B))
        assert actual == expected, (I, actual, expected)
        fibers[I] = sum(columns[J] for J in actual)
    seen = set()
    for I in transferred:
        J = psi(I,B)
        assert J not in seen and psi(J,B) == I and loc(J,B)[1] == 1
        seen.add(J)
        fibers[J] += fibers.pop(I)
    assert all(x >= 0 for x in fibers.values())
    ones = Counter()
    for J in comps(n-1):
        I = (1, *J)
        key = tuple(sorted(I))
        value = deltad(I,B)
        sums34[key] += theta_terms(I,a,b)*weight(I)
        sums31[key] += value*weight(I)
        target = rev1(I,B) if value < 0 else I
        ones[target] += value
    assert all(x >= 0 for x in ones.values())
    assert sums34 == sums31 and all(v >= 0 for v in sums34.values())
    return len(columns), len(fibers)+len(ones), len(sums34)


if __name__ == '__main__':
    cap = int(sys.argv[1]) if len(sys.argv) > 1 else 21
    total = [0, 0, 0, 0]
    for n in range(8, cap+1):
        for b in range(3, (n-2)//2+1):
            values = audit(n-b-2,b)
            total = [v+w for v,w in zip(total, (1,*values))]
    print('max n, graphs, no-one orderings, final groups, coefficient pairs:', cap,*total)
