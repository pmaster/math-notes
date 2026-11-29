"""Check every five-square multiplicity below the analytic cutoff, two ways."""

from math import isqrt


def partition_counts(limit):
    """Unbounded knapsack by positive root, then pad to five with zeros."""
    counts = [[0] * (limit + 1) for _ in range(6)]
    counts[0][0] = 1
    for root in range(1, isqrt(limit) + 1):
        square = root * root
        for size in range(1, 6):
            for total in range(square, limit + 1):
                counts[size][total] += counts[size - 1][total - square]
    return [sum(column) for column in zip(*counts)]


def sorted_tuple_counts(limit):
    """List each nondecreasing 5-tuple of roots with sum of squares ≤ limit."""
    totals = [0] * (limit + 1)
    for a in range(isqrt(limit // 5) + 1):
        for b in range(a, isqrt((limit - a*a) // 4) + 1):
            ab = a*a + b*b
            for c in range(b, isqrt((limit - ab) // 3) + 1):
                abc = ab + c*c
                for d in range(c, isqrt((limit - abc) // 2) + 1):
                    abcd = abc + d*d
                    for e in range(d, isqrt(limit - abcd) + 1):
                        totals[abcd + e*e] += 1
    return totals


if __name__ == '__main__':
    limit = 6999
    counts = partition_counts(limit)
    assert counts == sorted_tuple_counts(limit)
    assert set(range(1, 448)) <= set(counts)
    assert 448 not in counts
    last_small = max(n for n, count in enumerate(counts) if count < 449)
    assert last_small == 3057
    print(f'Both enumerations agree for 0 through {limit}.')
    print(f'Every multiplicity 1 through 447 occurs; 448 does not.')
    print(f'Largest n in the check with fewer than 449 representations: {last_small}.')
