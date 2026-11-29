"""Exact transfer for the set of sliding-median outputs of nine letters."""
from collections import Counter
from math import comb


def machine():
    masks = range(512)
    fan = [0] * 512
    labels = [0] * 128
    for t in masks:
        a, b, c = t, t >> 1, t >> 2
        y = ((a & b) | (b & c) | (a & c)) & 127
        labels[y] |= 1 << t
        for s in masks:
            fresh = s ^ t
            if s & t == s and not fresh & (fresh << 1):
                fan[s] |= 1 << t
    nodes = [0, 1]
    lookup = {s: i for i,s in enumerate(nodes)}
    reachable = []
    edges = []
    for node in nodes:
        reach = 0
        bits = node
        while bits:
            first = bits & -bits
            reach |= fan[first.bit_length()-1]
            bits ^= first
        row = []
        for label in labels:
            child = reach & label
            if child not in lookup:
                lookup[child] = len(nodes)
                nodes.append(child)
            row.append(lookup[child])
        reachable.append(reach)
        edges.append(row)
    return fan, labels, nodes, reachable, edges


def certificate(verbose=True):
    fan, labels, nodes, reachable, edges = machine()
    histograms = [Counter(row) for row in edges]
    v = [[node >> 511 for node in nodes]]
    for _ in range(10):
        v.append([sum(m*v[-1][j] for j,m in h.items()) for h in histograms])
    assert all(sum((-1)**k*comb(8,k)*v[10-k][i] for k in range(9)) == 0
               for i in range(len(nodes)))
    initial = [w[1] for w in v[1:10]]
    assert initial == [0, 2, 193, 2054, 10735, 38768, 111311, 273124, 597477]
    numerator = [sum((-1)**k*comb(8,k)*initial[n-k] for k in range(n+1))
                 for n in range(9)]
    assert numerator == [0, 2, 177, 566, -405, -268, 121, 8, -1]
    for n in range(1,9):
        assert 1260*initial[n] == (50*n**7+1631*n**6+7511*n**5-5950*n**4
                                   -3115*n**3+4319*n**2-3186*n+1260)
    if verbose:
        print("Reachable states including the dead state:", len(nodes))
        print("Initial counts:", initial)
        print("Numerator:", numerator)
    return fan, labels, nodes, reachable, edges, v


if __name__ == "__main__":
    certificate()
