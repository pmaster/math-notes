"""Verify the centroid profile inequality and the resulting three bounds."""
from math import comb

def directions(d):
    return (3**d-1)//2

def profile_counts(v):
    return sum(comb(x,2) for x in v),sum(comb(x,3) for x in v)

def verify(d,n,m):
    s,rem=divmod(n,3)
    D=m-s
    assert rem==2 and D%2==0
    p0,q0=profile_counts([s,s,s+2])
    C=(3*s-D)*p0-3*q0+D//2*(s+2)
    checked=0
    for x in range(max(0,n-2*m),n//3+1):
        for y in range(max(x,n-x-m),(n-x)//2+1):
            z=n-x-y
            values=(x,y,z)
            t=next(h for i,h in enumerate(values)
                   if all((h-other)%3 for j,other in enumerate(values) if i!=j))
            p,q=profile_counts(values)
            slack=C-(3*s-D)*p+3*q-D//2*t
            a,b,c=[h-s for h in values]
            assert 2*slack==D*(a*a+b*b+c*c-(t-s)-2)+3*a*b*c
            assert slack>=0
            checked+=1
    upper=(C*directions(d)-(3*s-D)*directions(d-1)*comb(n,2)
           +3*directions(d-2)*comb(n,3)-D//2*n*directions(d-1))
    return C,3*s-D,D//2,checked,upper

if __name__=="__main__":
    for args,expected in [
        ((8,764,288),(46064424,728,17,884,-205740)),
        ((9,2051,763),(901256748,1969,40,4840,-1419957)),
        ((10,5570,2050),(18188206080,5374,97,28324,-4092480))]:
        actual=verify(*args)
        assert actual==expected
        print(args[0],actual)
