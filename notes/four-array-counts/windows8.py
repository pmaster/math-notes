"""Exact polynomial and numerator checks for Hardin's eight-letter window count."""
from collections import Counter
from itertools import product
from math import comb


def count(n):
    # Four common central cells have sum t. The remaining cells a,b,c,d
    # obey a+b, b+c, c+d <= 3n-t.
    sums = Counter(map(sum,product(range(n+1), repeat=4)))
    total = 0
    for t, multiplicity in sums.items():
        u = 3*n-t
        choices = sum((1+min(n,u-b))*(1+min(n,u-c))
                      for b in range(min(n,u)+1) for c in range(min(n,u-b)+1))
        total += multiplicity * choices
    return total


def run():
    values = list(map(count,range(10)))
    expected = [1,132,2902,27024,154647,647404,2180310,6256170,15876783,36560854]
    assert values == expected
    p = [20160,126576,368044,636524,705397,507584,230146,59876,6813]
    assert all(20160*v == sum(c*n**i for i,c in enumerate(p))
               for n,v in enumerate(values))
    shifted = [0]+values[1:]
    numerator = [sum((-1)**j*comb(9,j)*shifted[i-j] for j in range(i+1))
                 for i in range(10)]
    assert numerator == [0,132,1714,5658,4815,1309,-30,36,-9,1]
    print("Values including the zero dilation:",values)
    print("Offset-one numerator:",numerator)


if __name__ == "__main__":
    run()
