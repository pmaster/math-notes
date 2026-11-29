"""Exact certificate for the four-term Ulam sequence A183527 (Python 3)."""
from collections import Counter
from itertools import combinations
from data import NUMERATOR


def candidate():
    # NUMERATOR / ((1-x)(1-x**73)), ascending powers starting at 0.
    cumulative = 0
    a = []
    for n in range(len(NUMERATOR) + 73):
        cumulative += NUMERATOR[n] if n < len(NUMERATOR) else 0
        a.append(cumulative + (a[n - 73] if n >= 73 else 0))
    index = len(NUMERATOR) - 1 - 73
    assert all(a[i] < a[i + 1] for i in range(len(a) - 1))
    return a[1:index], a[index:index + 73], cumulative


def finite_check(prefix, seeds, period, bound):
    targets = set(prefix)
    for seed in seeds:
        targets.update(range(seed, bound, period))
    one = [1, 0, 0, 0, 0]
    two = [0] * 5
    mask = (1 << bound) - 1
    for value in sorted(targets):
        for k in range(4, 0, -1):
            extension = (one[k - 1] << value) & mask
            two[k] |= (one[k] & extension) | ((two[k - 1] << value) & mask)
            one[k] |= extension
    unique = one[4] & ~two[4]
    target_bits = sum(1 << n for n in targets)
    assert (unique | 0b11110) == target_bits
    return len(targets)


def tail_check(prefix, seeds, period):
    residues = {a % period for a in seeds}
    assert len(residues) == len(seeds)
    tail = [{0}]
    for k in range(4):
        tail.append({(x + y) % period for x in tail[-1] for y in residues})
    many = set()
    for k in (2, 3, 4):
        for head in {sum(c) % period for c in combinations(prefix, 4-k)}:
            many.update((head + s) % period for s in tail[k])
    ones = Counter()
    for head in map(sum, combinations(prefix, 3)):
        for res in residues:
            z = (head + res) % period
            if z not in many:
                ones[z] += 1
    assert {r for r, count in ones.items() if count == 1} == residues
    return len(many), len(ones)


if __name__ == '__main__':
    prefix, seeds, period = candidate()
    bound = 4 * max(prefix + seeds) + 24 * period
    assert prefix[:4] == [1, 2, 3, 4]
    assert prefix[-1] < min(seeds) <= max(seeds) < min(seeds) + period
    print('prefix, period classes, period:', len(prefix), len(seeds), period)
    print('cutoff and prefix count:', bound, finite_check(prefix, seeds, period, bound))
    print('multi-tail classes, nonzero remaining counts:', tail_check(prefix, seeds, period))


