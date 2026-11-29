"""Check the marked-path equation by direct enumeration, then factor its discriminant."""

from collections import Counter
from itertools import combinations
import sympy as sp


def row(n):
    counts = Counter()
    for ups in combinations(range(2*n), n):
        word = ["D"] * (2*n)
        for j in ups:
            word[j] = "U"
        height = 0
        for step in word:
            height += 1 if step == "U" else -1
            if height < 0:
                break
        else:
            w = "".join(word)
            counts[sum(w.startswith("UDUUDU", j) for j in range(len(w)))] += 1
    return counts


x, z, y = sp.symbols("x z y")
poly = (z-x-z**2)*(1-(y-1)*x*(1+x)*z) - (y-1)*x**2*z**3
q = 3*x**8 + 8*x**7 + 5*x**6 + 2*x**5 + 5*x**4 - 12*x**3 + 10*x**2 + 2*x - 1
assert sp.expand(sp.discriminant(poly.subs(y, 0), z) + (1+x*x)*q) == 0
rows = [row(n) for n in range(11)]
assert rows[10] == {0: 12529, 1: 3585, 2: 627, 3: 54, 4: 1}
for mark in range(-2, 13):
    series = sum(x**(n+1)*sum(v*mark**k for k,v in r.items()) for n,r in enumerate(rows))
    remainder = sp.Poly(poly.subs({y: mark, z: series}), x).rem(sp.Poly(x**12, x))
    assert remainder.is_zero
print("Checked Dyck paths through semilength 10, the marked cubic, and its discriminant.")
