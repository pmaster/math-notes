"""Compare three exact elementary-coefficient calculations on small theta graphs."""
from collections import Counter
from functools import cache
from itertools import accumulate
from math import prod


def multiply(left, right):
    out = Counter()
    for i, x in left.items():
        for j, y in right.items():
            out[tuple(sorted(i + j))] += x * y
    return out


@cache
def power_sum(n):
    out = Counter()
    for j in range(1, n):
        for key, value in power_sum(n - j).items():
            out[tuple(sorted(key + (j,)))] += (-1) ** (j - 1) * value
    out[(n,)] += (-1) ** (n - 1) * n
    return out


def graph_edges(a, b, c):
    edges = set()
    next_vertex = 2
    for length in (a, b, c):
        path = [0, *range(next_vertex, next_vertex + length - 1), 1]
        edges.update(tuple(sorted(e)) for e in zip(path, path[1:]))
        next_vertex += length - 1
    return sorted(edges)


def from_graph(a, b, c):
    edges = graph_edges(a, b, c)
    n = a + b + c - 1
    power = Counter()
    for mask in range(1 << len(edges)):
        labels = list(range(n))
        for j, (v, w) in enumerate(edges):
            if (mask >> j) & 1 and labels[v] != labels[w]:
                old, new = labels[v], labels[w]
                labels = [new if label == old else label for label in labels]
        power[tuple(sorted(Counter(labels).values()))] += (-1) ** mask.bit_count()
    out = Counter()
    for partition, multiplicity in power.items():
        if multiplicity:
            term = Counter({(): multiplicity})
            for part in partition:
                term = multiply(term, power_sum(part))
            out.update(term)
    return out


def compositions(n):
    if n == 0:
        yield ()
        return
    for first in range(1, n + 1):
        for tail in compositions(n - first):
            yield (first,) + tail


def signed(a, b, c):
    n = a + b + c - 1
    out = Counter()
    for parts in compositions(n):
        w = parts[0] * prod(x - 1 for x in parts[1:])
        if not w:
            continue
        cuts = list(accumulate(parts))
        forward = [next(x for x in cuts if x >= t) - t for t in range(1, n + 1)]
        partial = [0, *accumulate(forward)]
        d = partial[a] + partial[b] + partial[c] - partial[n] - (parts[0] - 1)
        out[tuple(sorted(parts))] += w * d
    return out


def rectangular(a, b, c, r, singleton):
    n = a + b + c - 1
    m, rem = divmod(n - singleton, r)
    if rem or m == 0:
        return
    residues = [(length - singleton) % r for length in (a, b, c)]
    double_d = sum(t * (r - t) for t in residues) - (r - 1)
    w = (r - 1) ** m if singleton else r * (r - 1) ** (m - 1)
    assert double_d >= 0 and double_d % 2 == 0
    return (1,) * singleton + (r,) * m, w * double_d // 2


if __name__ == "__main__":
    count = 0
    for n in range(4, 14):
        for c in range(1, (n + 1) // 3 + 1):
            for b in range(max(2, c), (n + 1 - c) // 2 + 1):
                a = n + 1 - b - c
                graph = from_graph(a, b, c)
                assert graph == signed(a, b, c), (a, b, c)
                for r in range(2, n + 1):
                    for one in (0, 1):
                        pair = rectangular(a, b, c, r, one)
                        if pair:
                            key, value = pair
                            assert graph[key] == value, (a, b, c, key)
                count += 1
    print(f"All coefficients agree for {count} theta graphs through 13 vertices.")
