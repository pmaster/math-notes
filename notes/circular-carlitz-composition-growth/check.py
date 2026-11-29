"""Enumerate necklaces of compositions independently of the logarithmic formula."""
from math import gcd
from fractions import Fraction


def compositions(n):
    if n == 0:
        yield ()
    for first in range(1,n+1):
        for suffix in compositions(n-first):
            yield (first,)+suffix


def circular_count(n):
    result = 0
    for w in compositions(n):
        if len(w)>1 and any(a==b for a,b in zip(w,w[1:]+w[:1])):
            continue
        result += all(w<=w[i:]+w[:i] for i in range(1,len(w)))
    return result


def log_coeffs(a):
    n = len(a)-1
    b = [Fraction(0)]*(n+1)
    for j in range(1,n+1):
        derivative_sum = sum((i*b[i]*a[j-i] for i in range(1,j)), Fraction(0))
        b[j] = a[j] - derivative_sum/j
    return b


N = 16
g = [Fraction(1)]+[Fraction(0)]*N
l = [Fraction(0)]*(N+1)
for j in range(1,N+1):
    for i in range(1,N//j+1):
        g[i*j] += (-1)**i
        l[i*j] += Fraction((-1)**(i+1),i)
lg = log_coeffs(g)
for n in range(1,N+1):
    value = Fraction(1)
    for s in range(1,n+1):
        if n%s==0:
            totient = sum(gcd(i,s)==1 for i in range(1,s+1))
            value -= Fraction(totient,s)*(lg[n//s]+l[n//s])
    assert value == circular_count(n)
print("Verified the circular generating function by all compositions through n=16.")
