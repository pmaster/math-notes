"""Count small labeled degree-sequence graphs and check the simplicity factor."""
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb


@cache
def count(degrees):
    if not degrees:
        return 1
    d, *others = degrees
    total = 0
    for neighbors in combinations(range(len(others)), d):
        remainder = others[:]
        for j in neighbors:
            remainder[j] -= 1
        if all(r >= 0 for r in remainder):
            total += count(tuple(sorted((r for r in remainder if r),reverse=True)))
    return total


expected = [1,4,90,8400,1426950,366153480,134292027870,67095690261600]
for n,value in enumerate(expected,1):
    fixed = count((3,)*(n-1)+(1,)*(n+1))
    assert value == comb(2*n,n-1)*fixed
    degrees = (3,)*(n-1)+(1,)*(n+1)
    assert Fraction(sum(d*(d-1) for d in degrees),2*sum(degrees)) == Fraction(3*(n-1),4*n-2)
print("Verified the first eight graph counts and the simplicity parameter.")
