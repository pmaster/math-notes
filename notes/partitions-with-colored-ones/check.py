"""Compare coefficient extraction, a binomial transform, and the source prefix."""
from math import comb, exp, log, pi, sqrt

limit = 1000
q = [1] + [0]*limit
for size in range(2, limit + 1):
    for total in range(size, limit + 1):
        q[total] += q[total-size]
expected = [1,1,2,5,13,33,82,201,488,1176,2817,6714,15931,37647,88628,207914]
for n, term in enumerate(expected):
    literal = q[:n+1]
    for color in range(n):
        for k in range(n, 0, -1):
            literal[k] += literal[k-1]
    assert literal[n] == sum(comb(n,k)*q[k] for k in range(n+1)) == term
assert all(q[k] <= q[k+1] for k in range(2,limit))
for n in (100, 500, 1000):
    term = sum(comb(n,k)*q[k] for k in range(n+1))
    log_equivalent = n*log(2)+pi*sqrt(n/3)-1.5*log(n)+log(pi/6)+pi*pi/24
    print(n, "exact count / asymptotic equivalent =", round(exp(log(term)-log_equivalent), 5))
