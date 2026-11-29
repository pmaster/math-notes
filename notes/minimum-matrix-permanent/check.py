"""Compare literal permanents, the published recurrence, and the integral constants."""
from functools import cache
from itertools import permutations
from math import comb, exp, factorial, log, pi, prod, sqrt


@cache
def recurrence(n, q):
    if n == 0:
        return 1
    return sum(comb(q + 1, j) * (j + 1) * recurrence(n - 1, j)
               for j in range(q + 2))


for n in range(1, 10):
    direct = sum(prod(min(i, j) for i, j in enumerate(p, 1))
                 for p in permutations(range(1, n + 1)))
    assert direct == recurrence(n - 1, 0)

b = sqrt(2 / pi)
dt = 0.00025
weight = moment = 0.0
for i in range(28000):
    u = (i + 0.5) * dt
    dx = b * sqrt(2) * exp(-u * u) * dt
    weight += dx
    moment += (log(b) - u * u) * dx
assert abs(weight - 1) < 1e-11
assert abs(exp(1 + 2 * moment) - 2 / pi) < 1e-11
for n in (12, 24, 48, 80):
    print(n, exp((log(recurrence(n - 1, 0)) - 2 * log(factorial(n))) / n))
