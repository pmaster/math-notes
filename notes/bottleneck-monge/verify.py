"""Count strict chains of zero intervals and check both OEIS numerators."""
from collections import defaultdict
from itertools import product
from math import comb
from sympy import Poly, Symbol

x = Symbol("x")
targets = {
    8: [256,-4609,40669,-232695,961183,-3017869,7388387,-14256058,21694227,
        -25838259,23693517,-16267523,7986763,-2589705,474491,-32768],
    9: [512,-9985,96161,-607903,2821517,-10164757,29260931,-68263237,129682732,
        -200278047,249653465,-247990203,192418577,-113113161,48011519,-13562349,
        2175308,-131072],
}

def chains(rows, overlap):
    totals = [0]*(2*rows)
    for p in range(1, rows+1):
        states = {(lo,p): 1 for lo in range(1,p+1)}
        for length in range(1,2*p):
            totals[length] += comb(rows,p)*sum(v for (lo,hi),v in states.items() if lo==1)
            following = defaultdict(int)
            for (lo,hi),v in states.items():
                for a in range(1,lo+1):
                    for b in range(max(a,lo if overlap else lo-1),hi+1):
                        if (lo,hi)!=(a,b):
                            following[a,b] += v
            states = following
        assert not states
    return totals

def predicted(rows, columns, overlap):
    return 1 + sum(c*sum(comb(columns,n)*comb(n-1,h-1) for n in range(h,columns+1))
                   for h,c in enumerate(chains(rows,overlap)) if h)

def direct(rows,columns):
    def ok(bits):
        return all(bits[i*columns+k] or bits[j*columns+l] or
                   (not bits[i*columns+l] and not bits[j*columns+k])
                   for i in range(rows) for j in range(i+1,rows)
                   for k in range(columns) for l in range(k+1,columns))
    return sum(ok(m) for m in product((0,1), repeat=rows*columns))

if __name__ == "__main__":
    for rows in range(1,4):
        for columns in range(1,5):
            assert predicted(rows,columns,False)==direct(rows,columns)
    for rows, expected in targets.items():
        D=2*rows-1
        counts=chains(rows,True)
        numerator=x*(1-2*x)**D+sum(c*x**h*(1-2*x)**(D-h) for h,c in enumerate(counts) if h)
        assert Poly(numerator,x)==Poly(sum(c*x**(i+1) for i,c in enumerate(expected)),x)
        actual=direct(rows,2)
        assert actual==predicted(rows,2,False)=={8:4096,9:9728}[rows]
        print(rows, "two-column count", actual, "recurrence", predicted(rows,2,True), "chain counts", counts)
