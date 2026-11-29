"""Numerical quadrature for the leading constant and direct partition counts."""
from math import exp, expm1, pi, sqrt


def integrand(t):
    if t == 0:
        return 1.0
    value, u = 1.0, t
    while u < 50:
        value *= -expm1(-u)
        u *= 2
    return (-expm1(-t)-value)/t


def simpson(left, right, intervals):
    step = (right-left)/intervals
    values = [integrand(left+i*step) for i in range(intervals+1)]
    return step/3*(values[0]+values[-1]+4*sum(values[1:-1:2])+2*sum(values[2:-1:2]))


def constant(resolution):
    bounds = (0, 0.01, 0.1, 1, 4, 12, 24, 48)
    integral = sum(simpson(a,b,resolution) for a,b in zip(bounds,bounds[1:]))
    return exp(integral/2)*(2*pi)**(-1/4)*(pi*pi/12)**(1/8)/(2*sqrt(pi))


ordinary = constant(512)
assert abs(ordinary-constant(1024)) < 1e-11
distinct = 1/(2*12**0.25)
print("Unrestricted and distinct constants, numerical:", ordinary, distinct)

bound = 200
ways, subsets = [1]+[0]*bound, [1]+[0]*bound
for part in range(1,bound+1):
    if part.bit_count() % 2:
        for n in range(part,bound+1):
            ways[n] += ways[n-part]
        for n in range(bound,part-1,-1):
            subsets[n] += subsets[n-part]
assert all(x <= y for x,y in zip(subsets,subsets[1:]))
assert all(x <= y for x,y in zip(ways,ways[1:]))
assert ways[:16] == [1,1,2,2,4,4,6,7,11,12,16,19,25,29,37,44]
assert subsets[:16] == [1,1,1,1,1,1,1,2,2,2,2,3,3,4,5,5]
print("First 16 unrestricted counts:", ways[:16])
print("First 16 distinct counts:", subsets[:16])
