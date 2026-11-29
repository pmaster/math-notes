"""Exact connectivity and degree transfer for a three-column rectangle."""
from collections import Counter
from itertools import product

ROWS = list(product(range(4), repeat=3))


def add(state, row):
    old, components, closed, pending = state
    if any(closed >> x & 1 for x in row):
        return None
    if pending and row[1] == old[1]:
        return None
    colors = old + row
    k = len(old)
    parents = list(range(k+3))

    def root(i):
        while parents[i] != i:
            i = parents[i]
        return i

    def unite(i,j):
        parents[root(i)] = root(j)

    for i in range(k):
        unite(i, components[i])
        if old[i] == row[i]:
            unite(i,k+i)
    for i in range(2):
        if row[i] == row[i+1]:
            unite(k+i,k+i+1)
    new = [root(k+i) for i in range(3)]
    retired = {root(i) for i in range(k)} - set(new)
    all_components = {root(i) for i in range(k+3)}
    for v in retired:
        if any(colors[j] == colors[v] and j != v for j in all_components):
            return None
        closed |= 1 << colors[v]
    risk = bool(k and old[1] == row[0] == row[1] == row[2])
    return row,tuple(new.index(j) for j in new),closed,risk


def check():
    states = [add(((),(),0,False),(0,c,1)) for c in range(4)]
    lookup = {s:i for i,s in enumerate(states)}
    start = len(states)
    edges = []
    terminal = []
    for s in states:
        row, parts, _, _ = s
        terminal.append(int(row[0] == 2 and row[2] == 3 and
                            len(set(parts)) == len(set(row))))
        edges.append([])
        for r in ROWS:
            target = add(s,r)
            if target is None:
                continue
            if target not in lookup:
                lookup[target] = len(states)
                states.append(target)
            edges[-1].append(lookup[target])
    checks = [terminal]
    coeff = [1,-10,42,-96,129,-102,44,-8]
    for _ in range(8):
        v = checks[-1]
        checks.append([sum(v[t] for t in ns) for ns in edges])
    small = [sum(v[:start]) for v in checks]
    assert small == [0,8,104,670,3096,11786,39564,121678,350992]
    residual = [sum(c * checks[8-j][i] for j,c in enumerate(coeff))
                for i in range(len(states))]
    for k in range(len(states)):
        assert sum(residual[:start]) == 0
        if not any(residual):
            break
        residual = [sum(residual[t] for t in ns) for ns in edges]
    print("States:",len(states),"tested residual powers:",k+1)
    numer = [sum(c * small[n-j-1] for j,c in enumerate(coeff) if n-j>=1)
             for n in range(9)]
    assert numer == [0,0,8,24,-34,-4,14,16,8]
    for n in range(2,9):
        h = 2**n
        assert 6*small[n-1] == -4236+4281*h-4*(421+339*h)*n+6*(-32+25*h)*n**2-32*n**3
    print("Numerator:",numer)


if __name__ == "__main__":
    check()
