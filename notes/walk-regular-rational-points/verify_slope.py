"""Independent elementary verification of a rational slope certificate."""
from collections import defaultdict
from fractions import Fraction
from math import comb,gcd,isqrt
from pathlib import Path
import json
import sys

root=Path(__file__).parent
data=json.loads((root/sys.argv[1]).read_bytes())
assert not data["pending"]
by_pair=defaultdict(dict)
for B,G,d,p in data["witnesses"]:
    assert 1<=G<B<=data["max_B"] and gcd(B,G)==1 and d>=3 and d%2
    assert p>=2 and all(p%i for i in range(2,isqrt(p)+1))
    assert d not in by_pair[B,G]
    by_pair[B,G][d]=p

for B in range(2,data["max_B"]+1):
    for G in range(1,B):
        if gcd(B,G)!=1:continue
        recorded=by_pair[B,G]
        last=max(recorded,default=1)
        assert set(recorded)==set(range(3,last+1,2))
        s=last+4  # next possible odd exponent d+2
        assert s*G>=2*(2*B+G)
        # For R=a/B <= 2 the quotient ((1+G/(2B))^(s-1))/s
        # is nondecreasing for s>=2B/G. Check its actual threshold directly.
        assert s*G>=2*B
        assert (2*B+G)**(s-1)>=2*s*(2*B)**(s-1)
        by_prime=defaultdict(list)
        for d,p in recorded.items():
            m=(d-1)//2
            # At U^r, expand (1-Bt)^-1(1+Gt-Ut²)^-1.
            for r in (m,m-1):
                c=sum(comb(r+j,j)*(-G)**j*B**(d-2*r-j) for j in range(d-2*r+1))
                if c:break
            assert c%p, (B,G,d,p)
            by_prime[p].append(d)
        for p,degrees in by_prime.items():
            maxi=max(degrees)
            for a in range(p):
                # Multiply the three geometric series directly, using a
                # prefix recurrence, independently of the ternary recurrence.
                sums=[1]+[0]*maxi
                for v in (a,B,-a-G):
                    for n in range(1,maxi+1):
                        sums[n]=(sums[n]+v*sums[n-1])%p
                assert all(sums[d] for d in degrees),(B,G,p,a)
print("Verified",len(data["witnesses"]),"degree/slope exclusions for",len(by_pair),"reduced slopes, numerator at most",data["max_B"])
