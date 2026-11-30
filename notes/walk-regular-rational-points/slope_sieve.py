"""Exclude rational solutions for normalized slopes B:G with bounded numerator B."""
from argparse import ArgumentParser
from functools import cache
from math import gcd,isqrt
from pathlib import Path
import json

def prime_list(bound):
    return [p for p in range(2,bound+1) if all(p%i for i in range(2,isqrt(p)+1))]

def exponent_limit(B,G):
    m=(2*B+G-1)//G
    k=1
    while 2**k < 2*(1+m*k):
        k+=1
    return max((2*(2*B+G)+G-1)//G, 1+m*k)

@cache
def leading(B,G,d):
    result=B-((d+1)//2)*G
    if result:
        return result
    # P_j(U)=h_j(a,B,-a-G) with U=a(a+G).
    prior=[[1],[B-G],[(B-G)**2+B*G,1]]
    for j in range(3,d+1):
        v=[0]*(1+j//2)
        for poly,scale,shift in [(prior[2],B-G,0),(prior[1],B*G,0),
                                  (prior[1],1,1),(prior[0],-B,1)]:
            for i,coef in enumerate(poly):
                v[i+shift]+=coef*scale
        prior=[prior[1],prior[2],v]
    return next(coef for coef in reversed(prior[-1]) if coef)

def run(max_b,max_p):
    primes=prime_list(max_p)
    rows=[]
    pending=[]
    for B in range(2,max_b+1):
        for G in range(1,B):
            if gcd(B,G)!=1:continue
            S=exponent_limit(B,G)
            degrees=set(range(3,S-2,2))
            for p in primes:
                if not degrees:break
                remaining={d for d in degrees if leading(B,G,d)%p==0}
                largest=max(degrees)
                for a in range(p):
                    c=(a+G)%p
                    e1=(B-G)%p
                    e2neg=(a*c+B*G)%p
                    e3=(-a*B*c)%p
                    h0,h1,h2=1,e1,(e1*e1+e2neg)%p
                    for d in range(3,largest+1):
                        h0,h1,h2=h1,h2,(e1*h2+e2neg*h1+e3*h0)%p
                        if h2==0 and d in degrees:remaining.add(d)
                    if remaining==degrees:break
                for d in sorted(degrees-remaining):rows.append((B,G,d,p))
                degrees=remaining
            pending.extend((B,G,d) for d in sorted(degrees))
    return dict(max_B=max_b,prime_limit=max_p,witnesses=rows,pending=pending)

if __name__=="__main__":
    ap=ArgumentParser()
    ap.add_argument("bound",type=int);ap.add_argument("--prime-limit",type=int,default=397)
    args=ap.parse_args()
    result=run(args.bound,args.prime_limit)
    (Path(__file__).parent/f"slopes-{args.bound}.json").write_text(json.dumps(result,separators=(",",":")),encoding="utf8")
    print("witnesses",len(result["witnesses"]),"pending",len(result["pending"]),result["pending"][:35])
