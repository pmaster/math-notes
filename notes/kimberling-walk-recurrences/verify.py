"""Verify Mathar's two recurrences by exact arithmetic in function fields."""
from pathlib import Path
import json
from sympy import QQ
from sympy.polys.fields import field

directory = Path(__file__).resolve().parent
K, t = field('t', QQ)
zero = K.zero
one = K.one

def initial(nmax,kind):
    table = {}
    for i in range(2*nmax+1):
        for j in range(2*nmax+1-i):
            if i==j==0:
                table[i,j]=1
                continue
            diagonal=(abs(i-j)<=1 if kind=='A026710' else j>i)
            table[i,j]=(table.get((i-1,j),0)+table.get((i,j-1),0)
                        +diagonal*table.get((i-1,j-1),0))
    if kind=='A026710':
        return [0]+[sum(table[k,n-1-k] for k in range(n)) for n in range(1,nmax+1)]
    return [0,0]+[table[n-2,n+2] for n in range(2,nmax+1)]

def check(kind,x,radicand,A,B):
    p=json.loads((directory/(kind+'.json')).read_text())
    theta=[(A,B)]
    for degree in range(max(map(len,p))-1):
        a,b=theta[-1]
        e=x/x.diff(t)
        theta.append((e*a.diff(t),e*(b.diff(t)+b*radicand.diff(t)/(2*radicand))))
    ans=[zero,zero]
    from math import comb
    for j,poly in enumerate(p):
        for h,c in enumerate(poly):
            for k in range(h+1):
                mult=x**j*c*comb(h,k)*j**(h-k)
                for i in range(2):
                    ans[i]+=mult*theta[k][i]
    values=initial(15,kind)
    residual=[sum(sum(c*n**h for h,c in enumerate(poly))*values[n-j]
                  for j,poly in enumerate(p) if j<=n) for n in range(16)]
    assert all(v==0 for v in residual[11:])
    assert ans[1]==zero and ans[0]==sum(c*x**h for h,c in enumerate(residual))
    print(kind,'a[0..11] =',values[:12],'; residual[0..10] =',residual[:11])

def three_heights():
    x=t/(1+t**2)
    s=(1-t**2)/(1+t**2)
    # The system has (s-x^2)u-2t x^2 v=1; -t x^2u+(s-(1+t^2)x^2)v=t.
    a,b,c,d=s-x*x,-2*t*x*x,-t*x*x,s-(1+t*t)*x*x
    u=(d-b*t)/(a*d-b*c)
    v=(a*t-c)/(a*d-b*c)
    check('A026710',x,one,x*(1+x*x*(u+2*v))/(1-2*x),zero)

def upper_half_plane():
    x=(1-t**2)/4
    w=t**4+22*t**2-7
    def mul(p,q):
        a,b=p;c,d=q
        return a*c+b*d*w,a*d+b*c
    def inverse(q):
        a,b=q
        return a/(a*a-b*b*w),-b/(a*a-b*b*w)
    C=(1-t)/(2*x)
    S=((1-x)/(2*x),-1/(8*x))
    G=inverse((1-x*(C+S[0]),-x*S[1]))
    S2=mul(S,S)
    u,v=mul(G,mul(S2,S2))
    check('A026772',x,w,x*x*u,x*x*v)

if __name__=='__main__':
    three_heights()
    upper_half_plane()
