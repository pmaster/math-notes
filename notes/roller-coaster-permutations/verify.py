"""Check the deletion theorem from the runs of the actual shortened words."""
from itertools import permutations
from math import factorial

def is_turn(a,b,c):
    return a<b>c or a>b<c

def runs(word):
    return 1+sum(is_turn(*word[i:i+3]) for i in range(len(word)-2))

def canonical(n):
    swaps=range(1,n if n%2==0 else n-2,2)
    head=tuple(value for first in swaps for value in (first+1,first))
    return head if n%2==0 else head+(n,n-2,n-1)

def classification(w):
    turns=all(is_turn(*w[i:i+3]) for i in range(len(w)-2))
    left=(w[0]-w[2])*(w[0]-w[1])<0
    right=(w[-1]-w[-3])*(w[-1]-w[-2])<0
    return turns and left and right

for n in range(4,10):
    target=(n-1)*(n-2)+2
    first=None
    count=0
    for w in permutations(range(1,n+1)):
        actual=sum(runs(w[:j]+w[j+1:]) for j in range(n))
        assert actual<=target and (actual==target)==classification(w)
        if actual==target:
            first=w if first is None else first
            count+=1
    assert first==canonical(n)
    print(n, factorial(n), target, count, first, flush=True)
