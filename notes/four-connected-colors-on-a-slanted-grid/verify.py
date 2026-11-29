"""Exact transfer calculation for R. H. Hardin's slanted three-row grid."""

from itertools import product


colors = range(4)
cols = list(product(colors, repeat=3))
den = [1, -12, 63, -190, 363, -456, 377, -198, 60, -8]
num = [0, 0, 3, 4, 14, -88, 108, 8, -98, 60, 9, -16, 4]


def extend(state, new):
    old, partition, closed = state
    if any(closed & (1 << x) for x in new):
        return None
    # Nodes 0..2 are old component representatives, 3..5 are new cells.
    labels = list(partition) + [3, 4, 5]
    for i, x in enumerate(old):
        for j in (i, i - 1):
            if j >= 0 and x == new[j]:
                a, b = labels[i], labels[3 + j]
                labels = [a if z == b else z for z in labels]
    for x in colors:
        whole = {z for z, c in zip(labels, old + new) if c == x}
        live = {z for z, c in zip(labels[3:], new) if c == x}
        if whole - live:
            if len(whole) > 1:
                return None
            closed |= 1 << x
    last = labels[3:]
    return new, tuple(last.index(z) for z in last), closed


def accepting(state):
    col, partition, _ = state
    return all(col[i] != col[j] or partition[i] == partition[j]
               for i in range(3) for j in range(i))


def system():
    states = [((0, x, 2), (0, 1, 2), 0) for x in colors]
    index = {s: i for i, s in enumerate(states)}
    matrix, final = [], []
    for s in states:
        row, last = [], 0
        for col in cols:
            t = extend(s, col)
            if t is None:
                continue
            if t not in index:
                index[t] = len(states)
                states.append(t)
            row.append(index[t])
            if col[0] == 1 and col[2] == 3 and accepting(t):
                last += 1
        matrix.append(row)
        final.append(last)
    return matrix, final


def numerator_of_closed_form(n):
    return (-314880 + 315315 * 2**n - (139264 + 79785 * 2**n) * n
            + 5 * (-5248 + 1323 * 2**n) * n**2
            - 3280 * n**3 - 160 * n**4 - 16 * n**5)


def brute(n):
    fixed = {(0, 0): 0, (0, n-1): 1, (2, 0): 2, (2, n-1): 3}
    cells = list(product(range(3), range(n)))
    free = [p for p in cells if p not in fixed]
    adjacent = {
        p: [q for q in cells if abs(p[0]-q[0]) + abs(sum(p)-sum(q)) == 1]
        for p in cells
    }
    count = 0
    for values in product(colors, repeat=len(free)):
        f = fixed | dict(zip(free, values))
        seen = set()
        for start in fixed:
            stack = [start]
            seen.add(start)
            while stack:
                p = stack.pop()
                for q in adjacent[p]:
                    if q not in seen and f[q] == f[start]:
                        seen.add(q)
                        stack.append(q)
        count += len(seen) == len(cells)
    return count


def main():
    matrix, v = system()
    powers = [v]
    for _ in range(12):
        powers.append([sum(powers[-1][j] for j in row) for row in matrix])
    # Multiplying this vector identity by further powers of the transition
    # matrix proves the same recurrence at every later index.
    for j in range(len(v)):
        assert sum(c * powers[12-i][j] for i, c in enumerate(den)) == 0
    a = [0, 0] + [sum(w[:4]) for w in powers]
    for n in range(len(a)):
        actual = sum(c * a[n-j] for j, c in enumerate(den) if j <= n)
        assert actual == (num[n] if n < len(num) else 0), (n, actual)
    # Both sides obey the order-nine recurrence from index 13 onward.
    assert all(numerator_of_closed_form(n) == 240 * a[n] for n in range(4, 13))
    assert [brute(n) for n in (2, 3, 4)] == a[2:5]
    print(f"{len(v)} reachable states; {sum(map(len, matrix))} transitions.")
    print("Verified all numerator coefficients and the vector identity at power 12.")
    print("Direct grid enumeration at n = 2, 3, 4:", a[2:5])


if __name__ == "__main__":
    main()
