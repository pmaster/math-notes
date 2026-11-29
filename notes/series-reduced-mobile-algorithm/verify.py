"""Compare the finite sweep against the EGF differential equation."""
from math import comb


def literal(m):
    row=[1]+[0]*(m-1)
    for i in range(1,m):
        running=0
        for j in range(i,m):
            running+=row[j-1]
            row[j]=(j-i+2)*row[j]+running
    return row


def derivative_coefficients(m):
    # (1-2A)A'=1-A, using exponential generating coefficients.
    ans=[0,1]
    for n in range(1,m):
        ans.append(-ans[n]+2*sum(comb(n,j)*ans[j]*ans[n-j+1] for j in range(1,n+1)))
    return ans[1:]


if __name__=='__main__':
    reference=derivative_coefficients(80)
    for n in range(1,81):
        assert literal(n)==reference[:n]
    print('All finite truncations of lengths 1 through 80 agree.')

