"""Exact isoscent generating functions, using integer polynomial arithmetic in python-flint."""
from pathlib import Path
import json
from functools import cache
from flint import fmpz_mpoly_ctx

C=fmpz_mpoly_ctx.get(('x','s'))
X,S=C.gens()
ONE=C.constant(1)
ZERO=C.constant(0)

class Rat:
    def __init__(self,p,q=ONE):
        if isinstance(p,int):p=C.constant(p)
        assert q
        g=p.gcd(q)
        if q.leading_coefficient()<0: g=-g
        self.p=p//g
        self.q=q//g
    def __bool__(self):return bool(self.p)
    def __eq__(self,v):
        v=rat(v)
        return self.p==v.p and self.q==v.q
    def __hash__(self):return hash((tuple(self.p.to_dict().items()),tuple(self.q.to_dict().items())))
    def __add__(self,v):
        v=rat(v)
        return Rat(self.p*v.q+self.q*v.p,self.q*v.q)
    __radd__=__add__
    def __mul__(self,v):
        v=rat(v)
        return Rat(self.p*v.p,self.q*v.q)
    __rmul__=__mul__
    def __neg__(self):return Rat(-self.p,self.q)
    def __sub__(self,v):return self+-rat(v)
    def __rsub__(self,v):return rat(v)+-self
    def __truediv__(self,v):
        v=rat(v)
        return Rat(self.p*v.q,self.q*v.p)
    def __rtruediv__(self,v):return rat(v)/self

def rat(v):return v if isinstance(v,Rat) else Rat(v)
x,s=Rat(X),Rat(S)

def pieces(p):
    out={}
    for (i,j),c in p.to_dict().items():
        out.setdefault(j,{})[i,0]=c
    return {j:Rat(C.from_dict(v)) for j,v in out.items()}

def constant(f):
    if not f:return Rat(0)
    num,den=pieces(f.p),pieces(f.q)
    order=min(den)
    coeff=[]
    for n in range(order+1):
        value=num.get(n,0)-sum(den.get(order+j,0)*coeff[n-j] for j in range(1,n+1))
        coeff.append(value/den[order])
    return coeff[-1]

def stage(vals,j):
    out={}
    desc=x*(1+(j+1)*s)
    for (u,v),c in vals.items():
        assert u!=1
        for a,b,c0 in [(u,v,x*c*u/(1-u)),(Rat(1),u*v,-x*c*u*u/(1-u))]:
            w=1/(1-x*b)
            h=1+desc*w
            assert a!=h
            for key,f in [((a,b),(a-1)/(a-h)),((h,b),(1-h)/(a-h))]:
                if f:out[key]=out.get(key,0)+c0*w*f
    return {key:c for key,c in out.items() if c}

def run():
    d=Path(__file__).resolve().parent
    w=1/(1-x)
    vals={(1+x*(1+s)*w,Rat(1)):w}
    for j in range(1,5):
        if j in (3,4):
            ans=x*sum(constant(c*x*u/((1-x*v)*(1-x*u*v))) for (u,v),c in vals.items())
            inp=json.loads((d/f'{j}-ascents.json').read_text())
            pol=lambda a:sum(c*X**i for i,c in enumerate(a))
            assert ans==Rat(pol(inp['numerator']),pol(inp['denominator']))
            @cache
            def paths(n,i,t,k):
                if n==0:return int(k==0)
                return sum(paths(n-1,a,t+(a==i),k-(a>i)) for a in range(t+2) if a<=i or k)
            direct=[0]+[paths(n-1,0,0,j) for n in range(1,14)]
            for n in range(len(direct)):
                assert sum(c*direct[n-k] for k,c in enumerate(inp['denominator']) if k<=n)==inp['numerator'][n]
            print(j,"ascents:",len(vals),"input terms, exact rational identity verified.",flush=True)
        if j<4:vals=stage(vals,j)

if __name__=='__main__':run()
