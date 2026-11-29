"""Evaluate the defining integral, the constants and the example using mpmath."""
import mpmath as m

m.mp.dps = 45
def integral(v):
    return m.quad(lambda s: s/m.expm1(s) if s else 1,[0,v])
v = m.findroot(lambda w: w*w-integral(w), m.mpf("0.8"))
b = -m.expm1(-v)
d = m.exp(2*v)/b
c = v/(2*m.pi*m.sqrt(2-3*m.exp(-v)))
for name,value in (("v",v),("d",d),("upper",c),("lower",c*b),("lower expression at 2",c*b*d**m.sqrt(2)/2)):
    print(name,m.nstr(value,33))
assert m.mpf("0.088154883798697116") < c*b < m.mpf("0.088154883798697117")
