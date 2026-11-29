"""Exact finite verification for the Thue–Morse row-block determinants."""
from functools import cache
from itertools import combinations


def tm(n):
    return n.bit_count() % 2


@cache
def has_pair(r, b, rows, length):
    patterns = set()
    for a in range(rows):
        v = (a * r + b) % 128
        if v + length > 128:
            continue
        pattern = tuple(tm(v + j) ^ tm(v) for j in range(length))
        if pattern in patterns:
            return True
        patterns.add(pattern)
    return False


def offsets(h, t, r):
    u = 16 * h + t
    for k in range(32):
        lower = u * k // 16
        upper = ((u + 1) * k - 1) // 16 if k else 0
        last = ((u + 1) * (k + 1) - 1) // 16
        rows = h + int(k < max(r, 8 * t))
        if all(has_pair(r, b, rows, last - b + 1)
               for b in range(lower, upper + 1)):
            yield k


def small_pairs(n):
    mask = 2 ** n - 1
    seen = set()
    complementary_pairs = 0
    for i in range(n):
        v = sum(tm(n * i + j) << j for j in range(n))
        if v in seen:
            return True
        if v ^ mask in seen:
            complementary_pairs += 1
            if complementary_pairs == 2:
                return True
        seen.add(v)
    return False


def determinant(n):
    matrix = [[tm(n * i + j) for j in range(n)] for i in range(n)]
    sign = old = 1
    for k in range(n - 1):
        pivot = next((i for i in range(k, n) if matrix[i][k]), None)
        if pivot is None:
            return 0
        if k != pivot:
            matrix[k], matrix[pivot] = matrix[pivot], matrix[k]
            sign *= -1
        p = matrix[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = p * matrix[i][j] - matrix[i][k] * matrix[k][j]
                assert num % old == 0
                matrix[i][j] = num // old
        old = p
    return sign * matrix[-1][-1]


def main():
    worst_second = 0
    count = 0
    for h in range(4, 8):
        for t in range(16):
            for r in range(1, 128, 2):
                choices = offsets(h, t, r)
                assert next(choices, None) is not None
                second = next(choices, None)
                assert second is not None, (h, t, r)
                worst_second = max(worst_second, second)
                count += 1
    assert count == 4096
    print("Dyadic classes covered:", count, "largest second offset:", worst_second)
    rest = [n for n in range(1, 512)
            if (n < 4 or n % 2) and not small_pairs(n)]
    exact = {n: determinant(n) for n in rest}
    assert exact == {1: 0, 2: -1, 5: 0, 11: 9, 13: -9, 19: 270,
                     23: -900, 61: 0, 67: 0}, exact
    print("Remaining determinants for n < 512:", exact)


if __name__ == "__main__":
    main()
