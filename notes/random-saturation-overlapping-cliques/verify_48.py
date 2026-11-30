"""Exact non-induced F#48 copy and closure checks on two deterministic six-group batches."""

from itertools import combinations
import json


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def first(mask):
    return (mask & -mask).bit_length() - 1


def add_edge(adj, a, b):
    adj[a] |= 1 << b
    adj[b] |= 1 << a


def remove_edge(adj, a, b):
    adj[a] &= ~(1 << b)
    adj[b] &= ~(1 << a)


def find_copy(adj):
    """Enumerate every triangle 3,4,5, both tips 0,2, midpoint 1, then vertex 6."""
    for a, a_neighbors in enumerate(adj):
        for b in members(a_neighbors >> (a + 1) << (a + 1)):
            common = a_neighbors & adj[b]
            for c in members(common >> (b + 1) << (b + 1)):
                tips = common & adj[c]
                if tips.bit_count() < 2:
                    continue
                triangle = (1 << a) | (1 << b) | (1 << c)
                for u in members(tips):
                    for v in members(tips >> (u + 1) << (u + 1)):
                        used = triangle | (1 << u) | (1 << v)
                        for w in members(adj[u] & adj[v] & ~used):
                            for left, right in [(u, v), (v, u)]:
                                candidates = adj[w] & adj[left] & ~used
                                if candidates:
                                    return (left, w, right, a, b, c, first(candidates))
    return None


def graph_48():
    edges = set()
    for clique in [(0, 3, 4, 5), (2, 3, 4, 5), (0, 1, 6)]:
        edges.update(tuple(sorted(edge)) for edge in combinations(clique, 2))
    return sorted(edges | {(1, 2)})


def make_base(batches, fibers):
    n = batches * 18 * fibers
    width = fibers * 3
    adj = [0] * n
    tags = {}
    group_of = {}
    for v in range(n):
        group, slot = divmod(v, width)
        fiber, color = divmod(slot, 3)
        tags[group, fiber, color] = v
        group_of[v] = group
        for other in range(slot):
            if other < 4:
                add_edge(adj, v, group * width + other)

    residues = {1, 2, 4}
    sources = {}
    for batch in range(batches):
        for i, j in combinations(range(6), 2):
            step = 1 if (j - i) % 7 in residues else -1
            g = 6 * batch + i
            h = 6 * batch + j
            for fiber in range(fibers):
                for c in range(3):
                    d = (c + step) % 3
                    x, y = tags[g, fiber, c], tags[h, fiber, d]
                    add_edge(adj, x, y)
                    if batch == 0 and j == i + 1 and i % 2 == 0:
                        missing = 3 - c - d
                        sources[i, fiber, missing] = x, y

    for g in range(6, 6 * batches):
        for fiber in range(fibers):
            for c in range(3):
                y = tags[g, fiber, c]
                for i in (0, 2, 4):
                    for x in sources[i, fiber, c]:
                        add_edge(adj, x, y)
    return adj, group_of


def check_instance(pattern, batches, fibers):
    assert batches in (1, 2)
    adj, group_of = make_base(batches, fibers)
    n = len(adj)
    base_edges = sum(mask.bit_count() for mask in adj) // 2
    assert find_copy(adj) is None
    closed = 0
    closed_local = 0
    unclosed_local = 0
    for x, y in combinations(range(n), 2):
        if adj[x] & (1 << y):
            continue
        add_edge(adj, x, y)
        copy = find_copy(adj)
        if group_of[x] != group_of[y]:
            assert copy and len(set(copy)) == 7, (x, y)
            assert all(adj[copy[i]] & (1 << copy[j]) for i, j in pattern)
            closed += 1
        else:
            if copy:
                assert len(set(copy)) == 7
                assert all(adj[copy[i]] & (1 << copy[j]) for i, j in pattern)
                closed_local += 1
            else:
                unclosed_local += 1
        remove_edge(adj, x, y)
    if 3 * fibers - 4 >= 3:
        assert unclosed_local == 0
    return dict(batches=batches, fibers_per_batch=fibers, groups=6 * batches,
                vertices=n, base_edges=base_edges, base_contains_F=False,
                closed_cross_group_nonedges=closed, closed_local_nonedges=closed_local,
                unclosed_local_nonedges=unclosed_local)


def main():
    pattern = graph_48()
    p_adj = [0] * 7
    for x, y in pattern:
        add_edge(p_adj, x, y)
    assert find_copy(p_adj) is not None
    alpha = max(len(s) for k in range(8) for s in combinations(range(7), k)
                if all(not (p_adj[x] & (1 << y)) for x, y in combinations(s, 2)))
    bare = [(x, y) for x, y in pattern if not (p_adj[x] & p_adj[y])]
    results = [check_instance(pattern, batches=batches, fibers=fibers)
               for batches, fibers in [(2, 2), (1, 3)]]
    print(json.dumps(dict(pattern_edges=pattern, independence_number=alpha,
                          edges_outside_triangles=bare, exact_tests=results), indent=2))


if __name__ == '__main__':
    main()
