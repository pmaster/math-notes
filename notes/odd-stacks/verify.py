"""Verify the seven-lag recurrence for A202846 over Q(z,sqrt(D)). Requires SymPy."""
import sympy as sp

z,n,h = sp.symbols('z n h')
D = 1-2*z-z**2-2*z**3+z**4
S = (1-z+z**2-h)/(2*z**2)
# Since h^2=D, division by h is multiplication by h/D.
raw = z**2*(1-z**2)*S*(S-1)*h/((1+z**2)*D)
numerator,denominator=sp.fraction(sp.together(raw))
poly=sp.Poly(sp.rem(numerator,h**2-D,h),h)
G=tuple(sp.cancel(poly.nth(j)/denominator) for j in (0,1))

def euler(pair):
    a,b=pair
    return sp.factor(z*a.diff(z)),sp.factor(z*(b.diff(z)+b*D.diff(z)/(2*D)))

P=[
 (n+2)*(13230*n**2-96611*n+147133),
 -44206*n**3+292903*n**2-261197*n-341332,
 2*(17746*n**3-141629*n**2+231187*n+123600),
 2*(-26460*n**3+157889*n**2-64195*n-381418),
 2*(35492*n**3-320849*n**2+745453*n-240088),
 2*(-13230*n**3+98869*n**2-160610*n-79637),
 48722*n**3-428591*n**2+982443*n-433110,
 -(n-6)*(17746*n**2-68387*n+43705)]
powers=[G]
for _ in range(3):
    powers.append(euler(powers[-1]))
def coefficient(k):
    return sp.expand(sum(z**j*sp.Poly(p.subs(n,n+j),n).nth(k) for j,p in enumerate(P)))
residual=[sp.factor(sum(coefficient(k)*powers[k][i] for k in range(4))) for i in (0,1)]
print(residual)
assert residual[1]==0 and sp.Poly(residual[0],z).degree()<8
initial=[0,0,0,1,3,6,16,44]
boundary=[sum(P[j].subs(n,i)*initial[i-j] for j in range(i+1)) for i in range(8)]
assert sp.expand(residual[0]-sum(c*z**i for i,c in enumerate(boundary)))==0
print('Boundary coefficients, in degrees zero to seven:',boundary)

