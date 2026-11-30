"""Exact finite search for Siegl's lower bound on posets with a three-element chain."""

from collections import Counter
from functools import cache
from itertools import combinations, permutations
from math import factorial, prod
import argparse
import json
import random
import time


@cache
def partitions(n, limit):
    if not n:
        return [()]
    return [(a,) + tail for a in range(min(n, limit), 0, -1)
            for tail in partitions(n - a, a)]


def transpose(parts):
    return tuple(sum(size >= i for size in parts) for i in range(1, max(parts, default=0) + 1))


@cache
def coefficient(parts, powers):
    """Coefficient of a named monomial in a product of elementary functions."""
    if not parts:
        return int(not powers)
    if len(powers) < parts[0]:
        return 0
    total = 0
    for chosen in combinations(range(len(powers)), parts[0]):
        v = list(powers)
        for i in chosen:
            v[i] -= 1
        total += coefficient(parts[1:], tuple(sorted(filter(None, v), reverse=True)))
    return total


def compute(above):
    n = len(above)
    full = (1 << n) - 1
    cmpmask = [above[i] | sum(1 << j for j in range(n) if above[j] >> i & 1)
               for i in range(n)]
    chains = {0: ()}
    for s in range(1, full + 1):
        t = s & (s - 1)
        i = (s - t).bit_length() - 1
        if t in chains and not (t & ~above[i]):
            chains[s] = (i,) + chains[t]
    height = max(map(len, chains.values()))

    # Each unlabelled partition into chains has one block containing the least vertex.
    @cache
    def stable_partitions(s):
        if not s:
            return Counter({(): 1})
        total = Counter()
        v = s & -s
        for ch, vertices in chains.items():
            if ch & v and ch & s == ch:
                for key, count in stable_partitions(s ^ ch).items():
                    total[tuple(sorted((len(vertices),) + key, reverse=True))] += count
        return total

    monomial = stable_partitions(full)
    coeffs = {}
    for mu in partitions(n, n):
        if mu and mu[0] > height:
            continue
        lam = transpose(mu)
        a = monomial[mu] * prod(factorial(v) for v in Counter(mu).values())
        assert coefficient(lam, mu) == 1
        coeffs[lam] = a - sum(v * coefficient(p, mu) for p, v in coeffs.items() if v)

    by_height = {}
    for mask, vertices in chains.items():
        if mask:
            by_height.setdefault(len(vertices), []).append(mask)

    @cache
    def compatible(left, right):
        if not left:
            return True
        l, r = chains[left], chains[right]
        if any(above[y] >> x & 1 for x, y in zip(l, r)):
            return False
        return any(all(not (cmpmask[y] >> x & 1) for x, y in zip(image, r))
                   for image in permutations(l, len(r)))

    @cache
    def tableaux(cols, avail, left):
        if not cols:
            return int(avail == 0)
        return sum(tableaux(cols[1:], avail ^ mask, mask)
                   for mask in by_height[cols[0]]
                   if mask & avail == mask and compatible(left, mask))

    diffs = {}
    for lam, value in coeffs.items():
        count = tableaux(transpose(lam), full, 0)
        diffs[lam] = (value, count)
    return diffs


def samples(a, b, count, seed):
    # Lower part A, middle part B, and top vertex z. z covers selected B.
    # For each lower vertex incident to a selected B, all nonselected B
    # must cover it as well. This enforces (3+1)-freeness.
    rng = random.Random(seed)
    z = a + b
    seen = set()
    for _ in range(count * 20):
        top = rng.randrange(1, (1 << b) - 1)
        rest = (1 << b) - 1 - top
        rows = [rng.randrange(1 << b) for _ in range(a)]
        rows = [(r | rest) if r & top else r for r in rows]
        # Keep an actual induced 2+2 among the two lower levels.
        if not any(x & ~y and y & ~x for x, y in combinations(rows, 2)):
            continue
        if not any(x & top for x in rows):
            continue
        above = tuple((r << a) | (1 << z) for r in rows) + tuple(
            (1 << z) if top >> i & 1 else 0 for i in range(b)) + (0,)
        if above in seen:
            continue
        seen.add(above)
        yield above
        if len(seen) >= count:
            return


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    for key, value in [('lower', 3), ('middle', 4), ('count', 50), ('seed', 6)]:
        p.add_argument('--'+key, type=int, default=value)
    args = p.parse_args()
    # Complete chain and antichain give exactly e_1^n and n! e_n.
    for n in (3, 4, 5):
        d = compute(tuple((1 << n) - (1 << (j + 1)) for j in range(n)))
        assert d[(1,) * n] == (1, 1) and all(v == (0, 0) for k, v in d.items() if k != (1,) * n)
        assert compute((0,) * n) == {(n,): (factorial(n), factorial(n))}
    start = time.monotonic()
    total = shapes = strict = 0
    for above in samples(args.lower, args.middle, args.count, args.seed):
        checked = compute(above)
        total += 1
        shapes += len(checked)
        for shape, (actual, strong) in checked.items():
            if strong > actual:
                print(json.dumps(dict(above=above, shape=shape, coefficient=actual, strong=strong)), flush=True)
                raise SystemExit(2)
            strict += strong < actual
    print(json.dumps(dict(posets=total, shapes=shapes, strict=strict,
                          elapsed=round(time.monotonic()-start,2))))
