"""Compare the literal finite sweep with independent triangular basis extraction."""


def literal(m):
    row=[1]*m
    output=[row[0]] if m else []
    for i in range(1,m):
        for j in range(m-i):
            row[j+1]+=i*row[j]
            row[j]=i*row[j]+row[j+1]
        output.append(row[0])
    return output


def basis(n):
    residual=[1]*(n+1)
    product=[1]+[0]*n
    coeff=[]
    for k in range(n+1):
        if k:
            for j in range(n,0,-1):
                product[j]-=k*product[j-1]
            for j in range(1,n+1):
                product[j]-=k*product[j-1]
        value=residual[k]
        coeff.append(value)
        for j in range(n-k+1):
            residual[k+j]-=value*product[j]
    return coeff


if __name__=='__main__':
    reference=basis(80)
    for n in range(1,81):
        assert literal(n)==reference[1:n+1]
    print('All finite truncations of lengths 1 through 80 agree.')

