"""Check the two entry formulas using exact matrix logarithms."""
from fractions import Fraction as F
from math import comb, factorial, prod


def constants(limit):
    h = [F(0), F(1)]
    for k in range(2, limit + 1):
        total = sum(comb(k + j - 1, k + 1 - j) * h[j] for j in range(1, k))
        h.append(-total / (2 * (k - 1)))
    return [v * factorial(k) for k, v in enumerate(h)]


def entry(m, r, n, k):
    if r is None:
        numerator = factorial(n) // factorial(n - 2 * k)
        weight = F(numerator, factorial(k))
    else:
        weight = r**k * comb(n // 2, k) * prod(
            ((n + 1 - 2 * i) // 2) * r - 1 for i in range(k)
        )
    return weight * F(factorial(m + n - k - 1), factorial(m + n - 1))


def check(m, r, last, gamma):
    # Each dictionary represents the strict lower triangle of one row.
    u = [{n - 2*k: entry(m, r, n, k) for k in range(1, n//2 + 1)}
         for n in range(last + 1)]
    power = u
    result = [{} for _ in u]
    for e in range(1, last // 2 + 1):
        for n, row in enumerate(power):
            for j, value in row.items():
                result[n][j] = result[n].get(j, 0) + F((-1)**(e-1), e) * value
        next_power = [{} for _ in u]
        for n, row in enumerate(power):
            for j, value in row.items():
                for i, value2 in u[j].items():
                    next_power[n][i] = next_power[n].get(i, 0) + value * value2
        power = next_power
    checked = 0
    for n in range(last + 1):
        for k in range(n//2 + 1):
            expected = entry(m, r, n, k) * gamma[k] * F(
                factorial(m + n - 2*k), factorial(m + n - k - 1)
            )
            assert result[n].get(n-2*k, 0) == expected, (m, r, n, k)
            checked += 1
    return checked


if __name__ == "__main__":
    last = 30
    gamma = constants(last // 2)
    assert gamma[:8] == [0, 1, -1, 3, -14, 80, -468, 2268]
    total = sum(check(m, r, last, gamma)
                for m in (1, 2, 4, 9) for r in (None, 1, 2, 3, 7))
    print(f"{total} exact entry checks across 20 matrices of order {last+1}.")
