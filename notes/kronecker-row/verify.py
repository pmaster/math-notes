"""Compute two-row Kronecker coefficients by the Littlewood--Richardson rule."""



def partitions3(n):
    for c in range(n//3 + 1):
        for b in range(c, (n-c)//2 + 1):
            yield (n-b-c,b,c)


def lr(lam,alpha,beta):
    """Count LR tableaux of a three-row skew shape and fixed content."""
    d=[l-a for l,a in zip(lam,alpha)]
    if min(d)<0:
        return 0
    answer=0
    for j in range(min(d[1],beta[1])+1):
        # In an LR tableau row 1 is all ones, row 2 contains ones and twos.
        rows=[(d[0],0,0),(d[1]-j,j,0),
              (beta[0]-d[0]-d[1]+j,beta[1]-j,beta[2])]
        if min(rows[2])<0:
            continue
        counts=[0,0,0]
        for i,r in enumerate(rows):
            # When reading a weakly increasing row from right to left,
            # each block is where the lattice-word inequality is tightest.
            if r[2]+counts[2]>counts[1] or r[1]+counts[1]>counts[0]:
                break
            if i:
                top=rows[i-1]
                # Strict column increase: entries <= v below lie to the
                # left of the first entry >= v above (when columns overlap).
                if any(alpha[i]+sum(r[:v])>alpha[i-1]+sum(top[:v-1]) for v in (1,2,3)):
                    break
            counts=[c+w for c,w in zip(counts,r)]
        else:
            answer+=1
    return answer


def restricted_inner(lam,mu,r):
    if r<0:
        return 0
    n=sum(lam)
    small=list(partitions3(r))
    return sum(lr(lam,a,b)*lr(mu,a,b) for a in partitions3(n-r)
               if all(x<=min(y,z) for x,y,z in zip(a,lam,mu)) for b in small)


def value(k,N=None,offset=4):
    N=6*k+2*offset+4 if N is None else N
    l=(N-2*k,k,k)
    m=(N-2*k-offset,k+offset,k)
    return restricted_inner(l,m,k)-restricted_inner(l,m,k-1)


if __name__=='__main__':
    row=[value(k) for k in range(15)]
    print(row)
    assert row[:14]==[0,0,0,0,1,2,5,9,16,24,37,51,71,93]
    predicted = [0]*15
    for k in range(15):
        predicted[k]=int(k in (4,6))+sum(v*predicted[k-j] for j,v in ((1,2),(3,-1),(5,-3),(6,4)) if j<=k)
    assert predicted[:14]==row[:14] and (predicted[14],row[14])==(127,122)
    check=[restricted_inner((68,14,14),(64,18,14),r) for r in (14,13)]
    assert check==[431,309]
    print('Independent inner products:',check)
    for i in range(7):
        coeff=[int(j==i) - int(j==2*i+1) for j in range(19)]
        for power in (1,1,2,2,3):
            for j in range(power,len(coeff)):
                coeff[j]+=coeff[j-power]
        assert coeff==[value(k,offset=i) for k in range(19)]
    print('Verified row formula independently for 0<=i<=6, 0<=k<=18.')

