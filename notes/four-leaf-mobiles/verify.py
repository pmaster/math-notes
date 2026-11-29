"""Check the cyclic child-list calculation as an exact rational identity."""
from sympy import cancel, symbols

x = symbols("x")
u = x/(1-x)
a = u
b = cancel(u*(a*a+a.subs(x,x**2))/2)
c = cancel(u*(a*b+(a**3+2*a.subs(x,x**3))/3))
d = cancel(u*(a*c+(b*b+b.subs(x,x**2))/2+a*a*b+
              (a**4+a.subs(x,x**2)**2+2*a.subs(x,x**4))/4))
expected=x**5*(-1-x-5*x**2-6*x**3-9*x**4-5*x**5-2*x**6-2*x**7+x**9)/(
    (1+x*x)*(1+x+x*x)*(1+x)**3*(x-1)**7)
assert cancel(d-expected)==0
print(d.factor())
