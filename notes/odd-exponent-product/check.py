"""Compare literal coefficients and the weighted one-factor variance with source data."""
from fractions import Fraction
from pathlib import Path

def product(n,weighted):
    p=[1]
    for j in range(1,n+1):
        factor=list(enumerate(range(1,j+1))) if weighted else [(h,1) for h in [0,*range(1,2*j,2)]]
        out=[0]*(len(p)+factor[-1][0])
        for h,weight in factor:
            for k,a in enumerate(p):out[h+k]+=a*weight
        p=out
    return max(p)

for weighted,initial in [(False,[1,2,4,13,57,315,2057,15484]),(True,[1,2,7,49,562,9132,207915,6296448])]:
    assert [product(n,weighted) for n in range(1,9)]==initial
for j in range(1,101):
    p=[Fraction(2*(h+1),j*(j+1)) for h in range(j)]
    mu=sum(h*v for h,v in enumerate(p))
    assert sum((h-mu)**2*v for h,v in enumerate(p))==Fraction((j-1)*(j+2),18)
print('Both coefficient prefixes and 100 exact variance identities agree.')
