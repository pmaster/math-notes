"""Directly enumerate binary Lyndon words and multiply the Euler factors."""
from itertools import product

N = 14
table = [[0]*(N+1) for _ in range(N+1)]
for n in range(1, N+1):
    for bits in product("01", repeat=n):
        w = "".join(bits)
        if all(w < w[i:]+w[:i] for i in range(1, n)):
            k = n-len(w.lstrip("0"))
            table[n][k] += 1

for k in range(1, N+1):
    e = [1]+[0]*N
    for n in range(1, N+1):
        for _ in range(table[n][k]):
            for j in range(n, N+1):
                e[j] += e[j-n]
    q = [1]
    for n in range(1, N+1):
        q.append(sum(q[max(0,n-k-1):n]))
    expected = q if k == 1 else [1]+[0]*k+q
    assert e == expected[:N+1]
print("Verified every column through binary word length 14.")
