"""Verify Mathar's recurrence by an identity of rational functions (SymPy)."""
import sympy as S

h,n = S.symbols("h n")
x=4*(h**2-1)/(h**2+3)**2
v=(h**2-2*h+5)/(h**2+3)
euler_factor=S.cancel(x/S.diff(x,h))
A=S.cancel(-euler_factor*S.diff(v,h)/v)
P=[
24*(365025561*n-1672569283)*(n-1)*(n-2)*(2*n-1),
-4*(n-2)*(27129169947*n**3-209577621466*n**2+463278020461*n-314084557758),
2*(-28823853823*n**4+487259692534*n**3-3105214937957*n**2+8814274338098*n-9143920331436),
4*(276083065830*n**4-4172118623320*n**3+24824880820695*n**2-69263721795041*n+75832154222148),
-587491214125*n**4+9941738070620*n**3-75070680472775*n**2+281912285021344*n-413197788157152,
2*(-1186924847911*n**4+26108844767699*n**3-211936472383904*n**2+757584729548632*n-1009721693733312),
4*(2*n-11)*(328530544924*n**3-5280431217363*n**2+28334632524947*n-50473913356356),
-72*(4143100547*n-18456753180)*(n-6)*(2*n-11)*(2*n-13)]
powers=[A]
for _ in range(4):
    powers.append(S.factor(euler_factor*S.diff(powers[-1],h)))
terms=[]
for j,poly in enumerate(P):
    q=S.Poly(poly.subs(n,n+j),n)
    op=S.factor(sum(q.nth(k)*powers[k] for k in range(q.degree()+1)))
    terms.append(x**j*op)
initial=[0,1,1,4,9,36,112,428]
boundary=[sum(P[j].subs(n,i)*initial[i-j] for j in range(i+1)) for i in range(8)]
remainder=S.cancel(S.together(sum(terms)-sum(c*x**i for i,c in enumerate(boundary))))
assert remainder == 0
print("Exact differential identity verified. Boundary coefficients:", boundary)

