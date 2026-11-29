"""Verify both identities as rational functions over the integers."""
import sympy as s

u = s.symbols("u")
x = (u-1)/u**3
A = (u-1)/(2-u) - x/(1-x)
H = u/(2-u)
assert s.cancel((H-1)*(H+1)**2 - 8*x*H**3) == 0
cubic = ((1-x)**3*(1-8*x)*A**3 + (1-x)**2*(2-11*x-12*x**2)*A**2
         + (1-x)*(1-4*x-12*x**2-6*x**3)*A - x*x*(3+3*x+x*x))
assert s.cancel(cubic) == 0


def D(f):
    return s.factor(x*s.diff(f, u)/s.diff(x, u))


def apply(f, i, a, b, c):
    """Apply the polynomial a(D+i)^2+b(D+i)+c."""
    first = D(f)
    return a*D(first) + (2*i*a+b)*first + (a*i*i+b*i+c)*f


polys = [(4,-2,0), (-71,112,-48), (393,-1173,888), (-648,3240,-4032)]
lhs = sum(x**i*apply(A,i,*p) for i,p in enumerate(polys))
rhs = 7*apply(1/(1-x),0,46,-311,456) - 3192 - 1337*x - 90*x*x - 72*x**3
assert s.cancel(lhs-rhs) == 0
print("Verified the cubic and coefficient recurrence as exact rational identities.")
