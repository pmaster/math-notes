from math import comb
from math import isqrt
def primerange(lo,hi):
    return (p for p in range(max(lo,2),hi) if all(p%i for i in range(2,isqrt(p)+1)))
from functools import lru_cache
def coefs(n,e,h,p):
    a=[1]; t=1
    for r in range(1,n+1):
        t=t*(h+2*r-2)*pow(1+2*e+2*r-2,-1,p)%p
        a.append(((-1)**r *comb(n,r)*t)%p)
    return a
def strip(a,t,p):
    q=[]
    for x in a:
        q.append((x+(q[-1] if q else 0)*t)%p)
    return q[:-1] if q[-1]==0 else []
def split(a,p):
    n=len(a)-1
    clusters={}
    for t in range(p):
        while len(a)>1 and (q:=strip(a,t,p)):
            a=q;clusters[t]=clusters.get(t,0)+1
        if len(a)==1: break
    return clusters if len(a)==1 else None
def candidates(n,e,p):
    bad={(-2*(n-j))%p for j in range(2,n+1) if (p-1)%j}
    bad|={(1+2*e+2*(n-j))%p for j in range(2,n+1) if (p-1)%j}
    return {h:C for h in range(p) if h not in bad and (C:=split(coefs(n,e,h,p),p)) is not None}
if __name__=='__main__':
    import sys
    for m in range(int(sys.argv[1]),int(sys.argv[2])+1):
        n,e=divmod(m,2);mm=[]
        for p in primerange(2*n+2*e,2*n+2*e+int(sys.argv[3])):
            c=candidates(n,e,p)
            if not c: mm.append(p)
            if len(mm)==3:break
        print(m,mm,flush=True)

