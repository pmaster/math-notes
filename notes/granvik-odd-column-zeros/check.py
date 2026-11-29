"""Compare Granvik's recurrence, reduced forms and positive representations."""
from functools import cache
from math import isqrt


def odd_sums(limit):
    """Subtract consecutive rows of the source recurrence and work by column."""
    totals = [0] * (limit + 1)
    previous = [0] * (limit + 1)
    for k in range(1, limit + 1):
        column = [0] * (limit + 1)
        for n in range(k, limit + 1):
            column[n] = int(n == k) + previous[n - 1] - previous[n - k]
            if k % 2:
                totals[n] += column[n]
        previous = column
    return totals


@cache
def literal(n, k):
    if k == 1:
        return int(n == 1)
    if n < k:
        return 0
    return (1 + sum(literal(n - i, k - 1) for i in range(1, k))
            - sum(literal(i, k) for i in range(1, n)))


@cache
def six_hurwitz(discriminant):
    """Six times the Hurwitz class number, including imprimitive forms."""
    total = 0
    for a in range(1, isqrt(discriminant // 3) + 1):
        for b in range(-a, a + 1):
            c, remainder = divmod(b*b + discriminant, 4*a)
            if remainder or c < a or (b < 0 and (-b == a or a == c)):
                continue
            if b == 0 and a == c:
                total += 3
            elif b == a == c:
                total += 2
            else:
                total += 6
    return total


def represented_through(limit):
    counts = [0] * (limit + 1)
    for x in range(1, isqrt(limit // 3) + 1):
        y = x
        while y*y + 2*x*y <= limit:
            for z in range(y, (limit - x*y) // (x + y) + 1):
                permutations = 1 if x == z else 3 if x == y or y == z else 6
                counts[x*y + x*z + y*z] += permutations
            y += 1
    return counts


def check(limit=1000):
    sums = odd_sums(limit)
    for n in range(1, 35):
        assert sums[n] == sum(literal(n, k) for k in range(1, n+1, 2))
    divisors = [0] * (limit + 1)
    for d in range(1, limit + 1):
        for n in range(d, limit + 1, d):
            divisors[n] += 1
    bound = isqrt(limit // 4)
    r3 = [0] * (limit // 4 + 1)
    for x in range(-bound, bound+1):
        for y in range(-bound, bound+1):
            for z in range(-bound, bound+1):
                norm = x*x + y*y + z*z
                if norm < len(r3):
                    r3[norm] += 1
    representations = represented_through(limit)
    for n in range(1, limit + 1):
        if n % 4 in (1, 2):
            magnitude = 4 * six_hurwitz(4*n)
        elif n % 8 == 3:
            magnitude = 24 * six_hurwitz(n)
        elif n % 8 == 7:
            magnitude = 16 * six_hurwitz(n)
        else:
            magnitude = 16 * six_hurwitz(n) + 2 * r3[n//4]
        six_alpha = magnitude if n % 2 else -magnitude
        assert 24 * sums[n] == 12 * divisors[n] + six_alpha
        assert six_hurwitz(4*n) - 3*divisors[n] == 2*representations[n]
        if n % 4 == 2:
            assert -3*sums[n] == representations[n]
        assert (sums[n] == 0) == (n not in {1, 4} and representations[n] == 0)
    zeros = [n for n in range(1, limit+1) if sums[n] == 0]
    print(f"All identities agree for 1 through {limit}. Zeros: {zeros}")


if __name__ == "__main__":
    check()
