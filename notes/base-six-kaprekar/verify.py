"""Classify all nonzero fixed digit histograms in base six by nested digit pairs."""
from itertools import combinations

import z3


def with_first(a, b):
    yield [(a,b)]
    for i,j in combinations(range(a,b+1),2):
        if (i,j) != (a,b):
            for tail in with_first(i,j):
                yield [(a,b)] + tail


def chains():
    for a,b in combinations(range(6),2):
        yield from with_first(a,b)


def in_list(h):
    a,b,c,d,e,f=h
    return z3.Or(z3.And(a>=1,b>=1,b==c,c==d,d==e,a<=f,f<a+b),
                 z3.And(a==0,b==e,c==d,d==f,c>=1,b<=c),
                 z3.And(a==1,b==d-1,c==d+1,e==d+1,f==0,d>=1))


def solve():
    checked=0
    distinct=set()
    for chain in chains():
        key=tuple(chain)
        assert key not in distinct
        distinct.add(key)
        a,b=chain[-1]
        for center in range(a,b+1):
            x=z3.IntVector("x",len(chain)); z=z3.Int("z")
            h=[0]*6; out=[0]*6
            for (i,j),t in zip(chain,x):
                h[i]+=t; h[j]+=t
                delta=j-i
                out[delta]+=t;out[5-delta]+=t
            h[center]+=z;out[5]+=z
            top=chain[0][1]-chain[0][0];bottom=b-a
            out[5-top]-=1;out[6-top]+=1
            out[bottom]-=1;out[bottom-1]+=1
            good=z3.And(*(d==e for d,e in zip(h,out)),
                        z3.Or(top>1,z3.Sum(x)>1))
            s=z3.SolverFor("QF_LIA")
            s.add(z>=0,*(t>=1 for t in x),z3.Xor(good,in_list(h)))
            result=s.check()
            assert result==z3.unsat,(chain,center,s.model() if result==z3.sat else result)
            checked+=1
    print(f"{len(distinct)} chains and {checked} cases verified")

def small_integers():
    actual=[0,1,0,0,0,0,0,0]
    for x in range(1,6**7):
        digits=[]; t=x
        while t:
            t,r=divmod(t,6);digits.append(r)
        value=sorted(digits)
        lo=hi=0
        for i,j in zip(value,reversed(value)):
            lo=6*lo+i; hi=6*hi+j
        if hi-lo==x:
            actual[len(value)]+=1
    assert actual[1:]==[1,0,1,0,1,3,0],actual
    print("Canonical fixed points at lengths 1 through 7:",actual[1:])

if __name__=="__main__":
    solve()
    small_integers()
