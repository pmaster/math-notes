"""Exact certificate for the 27-sum square-entry array problem. Python 3.8+."""

from collections import Counter
from itertools import product
from math import prod


SQUARES = frozenset((0, 1, 4, 9, 16, 25))
START = (SQUARES, SQUARES)


def step(current, pair_sum):
    return frozenset(pair_sum - x for x in current if pair_sum - x in SQUARES)


def transition_table():
    pending = [START]
    table = {}
    while pending:
        state = pending.pop()
        if state in table:
            continue
        row = Counter()
        for s in range(28):
            nxt = step(state[0], s), step(state[1], 27 - s)
            if all(nxt):
                row[nxt] += 1
                pending.append(nxt)
        table[state] = row
    return table


def terminal_sizes(state):
    return tuple(map(len, state))


def count(n, table):
    current = {START: 1}
    for _ in range(n - 1):
        following = Counter()
        for s, weight in current.items():
            for t, multiplicity in table[s].items():
                following[t] += weight * multiplicity
        current = following
    return sum(weight * len(s[0]) ** ((n + 1) // 2) * len(s[1]) ** (n // 2)
               for s, weight in current.items())


def verify():
    table = transition_table()
    interior = set(table) - {START}
    assert len(interior) == 24
    assert all(START not in row for row in table.values())
    groups = sorted(set(map(terminal_sizes, interior)))
    assert groups == [(1, 1), (1, 2), (1, 4), (2, 1), (2, 2), (4, 1)]
    for group in groups:
        q = prod(group)
        vectors = [{s: int(terminal_sizes(s) == group) for s in table}]
        for _ in range(6):
            vectors.append({s: sum(c * vectors[-1][t] for t, c in row.items())
                            for s, row in table.items()})
        for s in interior:
            assert (q**3 * vectors[6][s] - 7*q**2 * vectors[4][s]
                    + 14*q * vectors[2][s] - 8*vectors[0][s]) == 0
    initial = [count(n, table) for n in range(2, 8)]
    assert initial == [28, 88, 180, 412, 772, 1684]
    # Independent check of the 2 by 2 base case by testing all square entries.
    assert sum(sum(x) == 27 for x in product(SQUARES, repeat=4)) == initial[0]
    print("25 live states including the start; 144 annihilator identities verified.")
    print("Initial array counts:", initial)


if __name__ == "__main__":
    verify()
