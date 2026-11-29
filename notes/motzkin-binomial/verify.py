"""Exact rational-function certificate for the four-lag recurrence for A344502."""
import sympy as sp

y,n=sp.symbols('y n')
x=y/((1+y)*(1+y+y**2))
theta=sp.factor(x/sp.diff(x,y))
A=sp.factor(theta*(1/y-y))
P=[-4*(3035*n-11997)*(2*n+1)*(n+1),
   2*(153546*n**3-490325*n**2-62942*n+71982),
   2*(-452090*n**3+1745622*n**2-1405285*n-226200),
   -2*(n-2)*(83741*n**2-200458*n-19650),
   -3*(n-2)*(n-3)*(46423*n+6938)]
powers=[A]
for _ in range(3):
    powers.append(sp.factor(theta*sp.diff(powers[-1],y)))
lhs=0
for j, pol in enumerate(P):
    q=sp.Poly(pol.subs(n,n+j),n)
    lhs+=x**j*sum(q.nth(i)*f for i,f in enumerate(powers))
initial=[1,2,7,29,128]
boundary=[sum(pol.subs(n,i)*initial[i-j] for j,pol in enumerate(P) if j<=i)
          for i in range(5)]
assert sp.cancel(lhs - sum(b*x**i for i,b in enumerate(boundary)))==0
print('Boundary coefficients in degrees 0 through 4:',boundary)

