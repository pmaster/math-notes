"""Check the formal differential identity and the first 100 antidiagonal sums.

The symbolic calculation uses SymPy. All divisions in it are exact.
"""
from math import factorial, comb
import sympy as sp


def check_identity():
    x,z = sp.symbols("x z")
    t = x**2/(1-x)
    fprime = ((1-t)*z-1)/t**2
    series = (z-1)/(x*(1-x)) + t*fprime/(1-x)**2
    derivative = sp.diff(series,x) + sp.diff(series,z)*fprime*sp.diff(t,x)
    p = 2-5*x-4*x**2+18*x**3-9*x**4-8*x**5+6*x**6
    q = -x**2+2*x**3+x**4-4*x**5+2*x**6
    assert sp.cancel(p*series+q*x*derivative-(2*x+x**2-4*x**3+2*x**4)) == 0


def word_count(k, length):
    all_distinct = comb(k,length)*factorial(length)
    repeated = sum(d*factorial(d)*comb(k,d)
                   for d in range(1,min(length-1,k)+1))
    return all_distinct+repeated


def check_terms():
    a = [sum(word_count(k,n+1-k) for k in range(1,n+1)) for n in range(101)]
    assert a[1:8] == [1,3,8,20,49,123,312]
    for n in range(7,101):
        assert (2*a[n]-5*a[n-1]-(n+2)*a[n-2]+2*(n+6)*a[n-3]
                +(n-13)*a[n-4]-4*(n-3)*a[n-5]+2*(n-3)*a[n-6]) == 0


if __name__ == "__main__":
    check_identity()
    check_terms()
    print("The polynomial identity and 100 antidiagonal sums passed.")
