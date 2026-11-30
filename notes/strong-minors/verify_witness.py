"""Exact, dependency-free checker for the fixed strong-minors witness.

Run from any directory with `python verify_witness.py`.  The coordinates are
integers; planarity is checked by exact orientation arithmetic, not by a
floating-point or networkx result.
"""
from itertools import combinations

V = tuple(range(9))
P = {
    0: (-9688, -4062), 1: (-1250, 2969), 2: (156, -2656),
    3: (5781, -1250), 4: (10000, -4062), 5: (156, 5781),
    6: (-1250, 4375), 7: (-1250, -1250), 8: (-2656, 156),
}
E = tuple(sorted((a, b) for a, b in (
    (0, 2), (0, 4), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3),
    (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (3, 4), (3, 5),
    (4, 5), (5, 6))))
Q = tuple(e for e in E if e not in ((3, 5), (4, 5)))
RECYCLE = {(3, 5): (0, 7), (4, 5): (1, 7)}


def orient(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def on_segment(a, b, c):
    return (orient(a, b, c) == 0 and min(a[0], b[0]) <= c[0] <= max(a[0], b[0])
            and min(a[1], b[1]) <= c[1] <= max(a[1], b[1]))


def intersects(e, f):
    a, b = (P[x] for x in e)
    c, d = (P[x] for x in f)
    oa, ob, oc, od = orient(a, b, c), orient(a, b, d), orient(c, d, a), orient(c, d, b)
    if oa == ob == oc == od == 0:
        return (on_segment(a, b, c) or on_segment(a, b, d)
                or on_segment(c, d, a) or on_segment(c, d, b))
    return ((oa == 0 and on_segment(a, b, c)) or (ob == 0 and on_segment(a, b, d))
            or (oc == 0 and on_segment(c, d, a)) or (od == 0 and on_segment(c, d, b))
            or (oa * ob < 0 and oc * od < 0))


def conflict(e, f):
    # Every host edge transmits a conflict, even when the edge is outside the chosen clique.
    host = set(E)
    return any(x == y or tuple(sorted((x, y))) in host for x in e for y in f)


def demands(D):
    if D < 5:
        raise ValueError("D must be at least 5")
    k, rem = divmod(D - 2, 2)
    t = ((D - 2) * 3) // 2
    d = {e: 1 for e in E}
    d[(0, 7)] = D - 4
    d[(1, 8)] = D - 4
    d[(5, 6)] = D - 2
    d[(1, 7)] = d[(3, 5)] = d[(4, 5)] = 1
    # Balanced triangle split.  Even D gives (k,k,k); odd D gives
    # (k+1,k,k), with the extra copy on the edge from 2 to 3.
    if rem == 0:
        d[(2, 3)] = d[(2, 4)] = d[(3, 4)] = k
    else:
        d[(2, 3)], d[(2, 4)], d[(3, 4)] = k + 1, k, k
    assert sum(d[e] for e in ((2, 3), (2, 4), (3, 4))) == t
    return d


def main():
    assert set(P) == set(V) and len(set(P.values())) == len(P)
    assert len(E) == 16 and len(set(E)) == 16
    crossings = [(e, f) for e, f in combinations(E, 2)
                 if not (set(e) & set(f)) and intersects(e, f)]
    assert not crossings, crossings
    embedded_vertices = [(e, v) for e in E for v in V if v not in e
                         and on_segment(P[e[0]], P[e[1]], P[v])]
    assert not embedded_vertices, embedded_vertices
    assert len(Q) == 14
    q_pairs = list(combinations(Q, 2))
    assert len(q_pairs) == 91
    assert all(conflict(e, f) for e, f in q_pairs)
    for pendant, qedge in RECYCLE.items():
        assert qedge in Q and not conflict(pendant, qedge)
    assert len(set(RECYCLE.values())) == 2
    for D in range(5, 21):
        d = demands(D)
        deg = {v: sum(w for e, w in d.items() if v in e) for v in V}
        assert sum(d[e] for e in Q) == 9 * D // 2 - 5
        assert max(deg.values()) == D
        assert all(x <= D for x in deg.values())
        if D % 2 == 0:
            assert d[(2, 3)] == d[(2, 4)] == d[(3, 4)]
        if D % 2:
            assert sorted(d[e] for e in ((2, 3), (2, 4), (3, 4))) == [
                (D - 3) // 2, (D - 3) // 2, (D - 1) // 2]
    print("OK: 9 vertices, 16 planar support edges, 91/91 Q conflicts")
    print("OK: 35 <- Q07 and 45 <- Q17 are distinct nonconflicting colors")
    print("OK: demand degrees attain D and never exceed D for every D=5..20")


if __name__ == "__main__":
    main()
