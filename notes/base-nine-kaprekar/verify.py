"""An exhaustive integer-arithmetic proof of the base-nine fixed-point series."""
from collections import Counter
from functools import reduce
from itertools import combinations, combinations_with_replacement
from math import gcd


def chains(lo, hi):
    for a, b in combinations(range(lo, hi + 1), 2):
        yield ((a, b),)
        for tail in children(a, b):
            yield ((a, b),) + tail


def children(lo, hi):
    for a, b in combinations(range(lo, hi + 1), 2):
        if (a, b) != (lo, hi):
            yield ((a, b),)
            for tail in children(a, b):
                yield ((a, b),) + tail


def equations(chain, center):
    # The variables are positive multiplicities minus one. The last column
    # is the constant coefficient. Each row is output count minus input count.
    rows = [[0] * (len(chain) + int(center is not None) + 1) for _ in range(9)]
    for k, (a, b) in enumerate(chain):
        gap = b - a
        for digit, delta in ((gap, 1), (8-gap, 1), (a, -1), (b, -1)):
            rows[digit][k] += delta
    if center is not None:
        rows[8][-2] += 1
        rows[center][-2] -= 1
    for row in rows:
        row[-1] = sum(row[:-1])
    top = chain[0][1] - chain[0][0]
    bottom = chain[-1][1] - chain[-1][0]
    for digit, delta in ((8-top, -1), (9-top, 1), (bottom, -1), (bottom-1, 1)):
        rows[digit][-1] += delta
    if top == 1:
        # The output loses its leading digit if there is just one pair.
        assert len(chain) == 1
        for row in rows:
            row[-1] += row[0]
    return rows


def normalize(row):
    d = reduce(gcd, row, 0)
    if not d:
        return tuple(row)
    if next(v for v in row if v) < 0:
        d = -d
    return tuple(v // d for v in row)


def reduce_rows(rows):
    # Replacing R by a*R-b*P while retaining P preserves the equations when
    # a is nonzero. All operations here are exact over the integers.
    rows = [normalize(row) for row in rows]
    count = 0
    for j in range(len(rows[0])):
        chosen = next((i for i in range(count, len(rows)) if rows[i][j]), None)
        if chosen is None:
            continue
        rows[count], rows[chosen] = rows[chosen], rows[count]
        pivot = rows[count]
        for i, row in enumerate(rows):
            if i != count and row[j]:
                rows[i] = normalize([pivot[j]*v-row[j]*p for p, v in zip(pivot, row)])
        count += 1
    return tuple(rows[:count])


def impossible(rows):
    for row in rows:
        if row[-1] != 0 and all(v * row[-1] >= 0 for v in row[:-1]):
            return True
    return False


# The coordinates below are (pair counts in chain order, central count).
# A column specifies the coefficient of one independent positive parameter.
families = {
    (((0,8),(1,8),(1,7),(2,7),(2,6),(3,6),(3,5),(4,5)),4):
        ((1,0,0,0,0,0,0,0,0),(0,1,1,1,1,1,1,1,1)),
    (((1,8),(2,7),(3,6),(3,5)),5): ((1,1,1,1,1),),
    (((1,8),(2,8),(2,7),(3,6),(3,5)),5):
        ((1,0,1,1,1,1),(0,1,0,1,0,1)),
    (((2,8),(3,6)),5): ((1,1,1),),
    (((2,8),(3,8),(3,6)),5): ((1,0,1,1),(0,1,0,1)),
}


def check_family(rows, columns):
    # Positive parameters are recoverable as individual coordinates. The
    # parametrized space has exactly the required dimension. For each row of
    # the original equations check that its affine polynomial vanishes there.
    n = len(columns[0])
    assert len(reduce_rows(rows)) + len(columns) == n
    for k in range(len(columns)):
        assert any(tuple(c[i] for c in columns) ==
                   tuple(int(t == k) for t in range(len(columns))) for i in range(n))
    assert all(any(col[i] > 0 for col in columns) for i in range(n))
    for row in rows:
        assert sum(row[:-1]) == row[-1]
        assert all(sum(a*b for a, b in zip(row, col)) == 0 for col in columns)


def verify_classification():
    seen = set()
    degrees = Counter()
    chain_count = case_count = 0
    for chain in chains(0, 8):
        chain_count += 1
        lo, hi = chain[-1]
        for center in [None, *range(lo, hi+1)]:
            case_count += 1
            rows = equations(chain, center)
            if impossible(rows) or impossible(reduce_rows(rows)):
                continue
            key = (chain, center)
            assert key in families and key not in seen
            seen.add(key)
            columns = families[key]
            check_family(rows, columns)
            degrees[tuple(2*sum(c[:-1])+c[-1] for c in columns)] += 1
    assert seen == set(families) and len(seen) == 5
    assert (chain_count, case_count) == (9231, 31510)
    assert degrees == Counter([(2,15),(9,),(9,5),(5,),(5,3)])
    print(f"{chain_count} chains, {case_count} disjoint cases, five nonempty parametrizations")


def multiply(p, q):
    out = Counter()
    for i, a in p.items():
        for j, b in q.items():
            out[i+j] += a*b
    return {i:a for i, a in out.items() if a}


def polynomial_check():
    denominator = {23:1,21:-1,20:1,18:-1,17:1,15:-1,8:-1,6:1,5:-1,3:1,2:-1,0:1}
    numerator = {24:1,23:1,22:-1,21:1,20:2,19:-1,18:1,17:3,16:-2,
                 14:3,13:-1,11:2,10:-1,8:2,6:-1,5:1,4:1,3:-1,1:1}
    terms = [(17,(2,15)),(9,(9,5)),(5,(5,3))]
    denoms = [multiply({0:1,a:-1}, {0:1,b:-1}) for _,(a,b) in terms]
    common = reduce(multiply, denoms, {0:1})
    left = Counter(multiply({1:1},common))
    for j, (d,_) in enumerate(terms):
        left.update(reduce(multiply, [p for i,p in enumerate(denoms) if i != j], {d:1}))
    assert multiply(left, denominator) == multiply(numerator, common)
    print("The cleared integer polynomial identity holds.")


def direct_check():
    for n in range(1, 11):
        count = int(n == 1)
        for digits in combinations_with_replacement(range(9), n):
            lo = hi = 0
            for a,b in zip(digits, reversed(digits)):
                lo = 9*lo+a
                hi = 9*hi+b
            value = hi-lo
            out = []
            while value:
                value,r = divmod(value,9)
                out.append(r)
            count += tuple(sorted(out)) == digits
        expected = int(n == 1) + sum(
            sum(int(n-a*i >= 0 and (n-a*i) % b == 0) for i in range(1,n//a+1))
            for a,b in [(9,5),(5,3)])
        expected += sum(int(n-2*i >= 15 and (n-2*i)%15 == 0) for i in range(1,n//2+1))
        assert count == expected, (n,count,expected)
    print("Ordinary subtraction agrees at every digit length 1 through 10.")


if __name__ == "__main__":
    verify_classification()
    polynomial_check()
    direct_check()
