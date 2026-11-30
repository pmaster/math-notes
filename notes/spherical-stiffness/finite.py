from math import isqrt
from bisect import bisect_left
from local import candidates
def primes_up_to(t):
    a=bytearray([1])*(t+1); a[:2]=bytes(2)
    for i in range(2,isqrt(t)+1):
        if a[i]: a[i*i::i]=bytes((t-i*i)//i+1)
    return [i for i in range(t+1) if a[i]]
def simple(n,e,p):
    N=(p-1)//2-e
    q=N-n
    return q>=1 and n>2*q+3 and 21*(n-q)>10*(p-1)
def divisor_certificate(n,e,p):
    N=(p-1)//2-e
    q=N-n
    if q<1 or n<=2*q+3: return False
    for i in range(N+1):
        j0=max(0,n-i);j1=max(0,i-q)
        if (j0<=1 or (p-1)%j0==0) and (j1<=1 or (p-1)%j1==0):
            return False
    return True
def main():
    P=primes_up_to(400000)
    tally={}; extras=[]; max_m={}
    for m in range(11,396741):
        n,e=divmod(m,2)
        k=bisect_left(P,2*n+2*e+3)
        if simple(n,e,P[k]):kind='simple'
        else:
            for p in P[k:k+16]:
                if n<=p-2*n+2: break
                if divisor_certificate(n,e,p):break
            else:p=None
            if p and divisor_certificate(n,e,p):kind='divisors'
            else:
                for p in P[bisect_left(P,2*n+2*e):k+32]:
                    if not candidates(n,e,p):break
                else:raise ArithmeticError(m)
                extras.append((m,p))
                kind='direct'
        tally[kind]=tally.get(kind,0)+1
        max_m[kind]=m
    print(tally, max_m, extras)
if __name__=='__main__': main()
