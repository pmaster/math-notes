"""Verify the signed determinant from its literal integer matrix."""
from math import prod, factorial

def determinant(matrix):
    """Bareiss elimination, with exact integer divisions and row pivoting."""
    n=len(matrix)
    previous=sign=1
    for k in range(n-1):
        pivot=next((i for i in range(k,n) if matrix[i][k]),None)
        if pivot is None:return 0
        if pivot!=k:
            matrix[k],matrix[pivot]=matrix[pivot],matrix[k]
            sign=-sign
        for i in range(k+1,n):
            for j in range(k+1,n):
                value=matrix[i][j]*matrix[k][k]-matrix[i][k]*matrix[k][j]
                matrix[i][j],remainder=divmod(value,previous)
                assert remainder==0
        previous=matrix[k][k]
    return sign*matrix[-1][-1]

def triangular(k):return k*(k+1)//2
for m in range(1,31):
    mat=[[triangular(2*j+2 if i>j else i+j+1) for j in range(m)] for i in range(m)]
    target=(2**m*factorial(m)+prod(range(1,2*m-2,2)))//3
    assert determinant(mat)==(-1)**(m-1)*target
print('All 30 signed determinants agree.')
