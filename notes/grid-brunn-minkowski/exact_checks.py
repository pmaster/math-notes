"""Exact checks for the grid and three-direction results. Uses only Python integers."""

from fractions import Fraction
from itertools import combinations, product


def cross(a, b, c):
    return (b[0]-a[0]) * (c[1]-a[1]) - (b[1]-a[1]) * (c[0]-a[0])


def half_hull(points):
    result = []
    for point in points:
        while len(result) >= 2 and cross(result[-2], result[-1], point) <= 0:
            result.pop()
        result.append(point)
    return result


def stats(points):
    ordered = sorted(points)
    hull = half_hull(ordered)[:-1] + half_hull(reversed(ordered))[:-1]
    if len(hull) < 3:
        return None
    edges = list(zip(hull, hull[1:] + hull[:1]))
    interior = sum(all(cross(a, b, point) > 0 for a, b in edges) for point in points)
    return len(points), interior, len(points) + interior - 2


def add_sets(left, right):
    return {(x + u, y + v) for x, y in left for u, v in right}


def progression_pair(X, U):
    def differences(levels):
        ordered = sorted(levels)
        return {y-x for x, y in zip(ordered, ordered[1:])}
    return len(differences(X) | differences(U)) == 1


def compare(ta, tb, tsum):
    gap = tsum-ta-tb
    assert gap >= 0
    discriminant = gap*gap - 4*ta*tb
    assert discriminant >= 0
    return discriminant


def projection_bound(a, b, c):
    s, t, u = sorted((a, b, c))
    d = max(0, s+t-u)
    return 2*s*t - (d*d+1)//2


def hexagon(p, q, r):
    return {(x+i, y-i) for x, y, i in product(range(p+1), range(q+1), range(r+1))}


def homothetic_hexagon(A, p, q, r):
    xmin = min(x for x, _ in A)
    ymin = min(y for _, y in A)
    width = max(x for x, _ in A) - xmin
    lengths = [divmod(width*i, p+r) for i in (p, q, r)]
    if any(remainder for _, remainder in lengths):
        return False
    first, second, third = (quotient for quotient, _ in lengths)
    translated = {(x+xmin, y+ymin+third) for x, y in hexagon(first, second, third)}
    return A == translated


def is_homothetic_hexagon(points, p, q, r):
    """Remove a translation and compare to the predicted saturated lattice hexagon."""
    xmin = min(x for x, _ in points)
    ymin = min(y for _, y in points)
    width = max(x for x, _ in points) - xmin
    scale = Fraction(width, p + r)
    lengths = [scale * n for n in (p, q, r)]
    if any(n.denominator != 1 for n in lengths):
        return False
    u, v, w = map(int, lengths)
    expected = {(x, y + w) for x, y in hexagon(u, v, w)}
    return {(x - xmin, y - ymin) for x, y in points} == expected


def subsets(values, minimum=1):
    return [s for k in range(minimum, len(values)+1) for s in combinations(values, k)]


def run():
    levels = subsets([0, 1, 3], minimum=2)
    grid_data = [(U, V, set(product(U, V))) for U, V in product(levels, repeat=2)]
    hex_data = [(p, q, r, hexagon(p, q, r)) for p, q, r in product((1, 2), repeat=3)]
    cases = list(subsets(list(product(range(3), repeat=2)), minimum=3))
    # These nonconsecutive axes exercise unordered projection widths and missing hull endpoints.
    cases += [tuple((3*x, y+2*x) for x, y in case) for case in cases]
    count = grid_count = hex_count = grid_eq = hex_eq = 0
    for case in cases:
        A = set(case)
        counts = stats(A)
        if counts is None:
            continue
        count += 1
        ta = counts[2]
        X = {x for x, _ in A}
        Y = {y for _, y in A}
        a, b, c = len(X)-1, len(Y)-1, len({x+y for x, y in A})-1
        assert ta <= projection_bound(a, b, c)
        for U, V, B in grid_data:
            p, q = len(U)-1, len(V)-1
            tb, tsum = stats(B)[2], stats(add_sets(A, B))[2]
            assert tb == 2*p*q
            assert tsum >= ta + tb + 2*(p*b+q*a)
            actual_eq = compare(ta, tb, tsum) == 0
            predicted_eq = (A == set(product(X, Y)) and p*b == q*a
                            and progression_pair(X, U) and progression_pair(Y, V))
            assert actual_eq == predicted_eq
            grid_eq += actual_eq
            grid_count += 1
        for p, q, r, B in hex_data:
            tb, tsum = stats(B)[2], stats(add_sets(A, B))[2]
            assert tb == 2*(p*q+p*r+q*r)
            mixed = p*b+q*a+r*c
            assert mixed*mixed >= ta*tb
            assert tsum >= ta+tb+2*mixed
            actual_eq = compare(ta, tb, tsum) == 0
            assert actual_eq == homothetic_hexagon(A, p, q, r)
            hex_eq += actual_eq
            hex_count += 1
    print(f"{count} planar inputs, {grid_count} grid pairs ({grid_eq} equalities), "
          f"{hex_count} hexagon pairs ({hex_eq} equalities).")
    A = {(0, 0), (4, 0), (0, 4), (1, 1)}
    for name, B in (("unit square", set(product(range(2), repeat=2))),
                    ("nonuniform grid", set(product((0, 1), (0, 1, 3)))),
                    ("unequal hexagon", hexagon(1, 1, 2))):
        S = add_sets(A, B)
        ta, tb, ts = stats(A)[2], stats(B)[2], stats(S)[2]
        print(name, "as (cardinality, interior, tr)", stats(A), stats(B), stats(S),
              "squared difference", compare(ta, tb, ts))
    for scale in (1, 2, 3):
        B = hexagon(1, 1, 2)
        A = hexagon(scale, scale, 2*scale)
        assert compare(stats(A)[2], stats(B)[2], stats(add_sets(A, B))[2]) == 0
    print("Three homothetic saturated hexagon equalities verified.")


if __name__ == "__main__":
    run()
