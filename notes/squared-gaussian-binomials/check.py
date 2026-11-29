"""Square the Gaussian polynomials and scan their full coefficient arrays."""
def convolve(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c

row=[[1]]
for n in range(25):
    for k,p in enumerate(row):
        sq=convolve(p,p)
        assert max(sq)==sq[k*(n-k)]==sum(a*a for a in p)
    nextrow=[[1]]
    for k in range(1,n+1):
        p=row[k]; shift=n+1-k; q=row[k-1]
        r=[0]*max(len(p),shift+len(q))
        for i,x in enumerate(p):r[i]+=x
        for i,x in enumerate(q):r[shift+i]+=x
        nextrow.append(r)
    row=nextrow+[[1]]
print('Every coefficient maximum through row 24 equals its predicted square sum.')
