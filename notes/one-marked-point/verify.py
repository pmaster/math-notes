"""Exact finite checks of the one-mark formulas."""
from itertools import permutations
from math import comb


def multiply(a, b, limit):
    return [sum(a[i] * b[n-i] for i in range(n+1)
                if i < len(a) and n-i < len(b)) for n in range(limit+1)]


def coefficients(k, limit):
    p = [comb(2*i, i) // (i+1) for i in range(k)]
    d = [1] + [-a for a in p]
    d3 = multiply(multiply(d, d, limit), d, limit)
    p2 = multiply(p, p, limit)
    b = []
    for n in range(limit+1):
        num = int(n == 1) - (p[n-1] if 1 <= n <= k else 0)
        if n >= 2:
            num += p2[n-2]
        b.append(num - sum(d3[j] * b[n-j] for j in range(1, n+1)))
    return b


def avoidance(p):
    return not any(p[i] < p[l] < p[j] for i in range(len(p))
                   for j in range(i+1, len(p)) for l in range(j+1, len(p)))


def verify():
    tables = {k: coefficients(k, 45) for k in range(1, 8)}
    for n in range(9):
        counts = dict.fromkeys(tables, 0)
        avoiders = 0
        for p in permutations(range(n)):
            if not avoidance(p):
                continue
            avoiders += 1
            earlier = [sum(y < x for y in p[:j]) for j, x in enumerate(p)]
            for k in counts:
                counts[k] += sum(v >= k for v in earlier) == 1
        assert avoiders == comb(2*n, n) // (n+1)
        assert all(counts[k] == tables[k][n] for k in counts)
    b = tables[3]
    assert b[4:10] == [5, 19, 61, 188, 523, 1387]
    signature = [3, 0, 1, -12, -3, 1, 18, 12, 8]
    for n in range(7, len(b)):
        assert b[n] == sum(c * b[n-i] for i, c in enumerate(signature, 1) if i <= n)
    print("63 direct coefficient checks; threshold-three recurrence verified for n=7..45.")


if __name__ == "__main__":
    verify()
