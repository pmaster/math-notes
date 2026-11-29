"""Eight colors modulo relabeling on the exact-distance-two strip."""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import factorial


def labelled(n,q):
    if n == 1:
        return q*q*(q-1)
    if q < 3:
        return 0
    row_factor = (q-3)*(q*q-5*q+7)
    return (q*(q-1)*(q-2))**2 * row_factor**(n-2)


def run():
    fixed = Counter(sum(i==v for i,v in enumerate(p)) for p in permutations(range(8)))
    def orbit(n):
        total = sum(freq*labelled(n,q) for q,freq in fixed.items())
        assert total % factorial(8) == 0
        return total//factorial(8)
    terms = [0]+[orbit(n) for n in range(1,8)]
    assert terms[:5] == [0,3,34,991,84521]
    coefficients = [1,-211,9385,-110913,253890]
    num = [sum(c*terms[i-j] for j,c in enumerate(coefficients) if i>=j)
           for i in range(8)]
    assert num == [0,3,-599,21972,-138229,-495045,558558,0]
    masses = [(q,Fraction(fixed[q]*labelled(2,q),factorial(8))) for q in range(4,9)]
    assert masses == [(4,9),(5,10),(6,10),(7,0),(8,Fraction(14,5))]
    print("Orbit counts:",terms[1:],"numerator:",num[:-1],"weights:",masses)


if __name__ == "__main__":
    run()
