from functools import cache
from math import comb

@cache
def completions(i, previous):
    if i == 0:
        return 1
    return sum(completions(i-1, j) for j in range(min(i, previous+1)+1))

def strings(n, digits=()):
    i = len(digits)
    if i == n:
        yield digits
        return
    largest = 0 if not digits else min(n-i, digits[-1]+1)
    for v in range(largest+1):
        yield from strings(n, digits+(v,))

values = [1] + [completions(n-1, 0) for n in range(1, 151)]
for n in range(11):
    assert sum(1 for _ in strings(n)) == values[n]
for n in range(1, len(values)):
    rhs = sum((-1)**k * comb(n//2+1-k, k+1) * values[n-1-k]
              for k in range(n//4+1))
    assert values[n] == rhs
print("Direct digit counts through n=10 and the completion recurrence through n=150 agree.")
