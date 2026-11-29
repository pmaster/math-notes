"""Compare a direct enumeration against independent gap-series coefficients."""
from collections import Counter
from math import comb

def compositions(n):
    if n==0:yield ()
    for first in range(1,n+1):
        for rest in compositions(n-first):yield (first,)+rest

def gap_count(n,k):
    count=0
    for m in range(1,n//k+1):
        remainder=n-k*m
        count+=int(remainder==0)
        for j in range(1,remainder//(m+1)+1):
            count+=comb(k+j,k)*comb(remainder-j*m-1,j-1)
    return count

for n in range(1,18):
    row=Counter(c.count(min(c)) for c in compositions(n))
    assert all(row[k]==gap_count(n,k) for k in range(1,n+1))
print('Every positive column through row 17 agrees with direct enumeration.')
