"""Enumerate the 32 choices of long chords and compute their best path lengths."""
from collections import defaultdict
from frontier import SIZES, LINKS

def local(k, first, last, omit_anchor=False):
    if k == 0:
        return 1
    n = k + 2
    adj = [[] for _ in range(n)]
    for a, b, weight in ([(i, i+1, 1) for i in range(n-1)]
                         + [(i, k+1, 2) for i in range(k)]):
        adj[a].append((b, weight))
        adj[b].append((a, weight))
    def visit(x, seen):
        if x == last:
            return 1
        possibilities = [w + visit(y, seen | {y}) for y, w in adj[x] if y not in seen]
        return max(possibilities, default=-1000)
    return visit(first, {first, k} if omit_anchor else {first})

def maximum(mask):
    # The two extra half-edges mark the ends of the global path.
    ends = [[(0, "start")]] + [[] for _ in range(7)] + [[(2, "end")]]
    edges = {}
    def edge(i, p, j, q):
        a, b = len(edges), len(edges)+1
        ends[i].append((p, a))
        ends[j].append((q, b))
        edges[a], edges[b] = b, a
    for j, (a, b) in enumerate(LINKS):
        if mask >> j & 1:
            edge(a, 1, b, 1)
    for i in range(8):
        if len(ends[i]) % 2:
            edge(i, 2, i+1, 0)
    assert len(ends[-1]) % 2 == 0

    mates = {}
    total = mask.bit_count()
    for k, ports in zip(SIZES, ends):
        positions = [0, k, k+1] if k else [0, 0, 0]
        if len(ports) == 4:
            both = [(p, tag) for p, tag in ports if p == 1]
            rest = [(p, tag) for p, tag in ports if p != 1]
            assert k and len(both) == len(rest) == 2
            segments = [(both, False), (rest, True)]
        else:
            assert len(ports) in (0, 2)
            segments = [(ports, False)] if ports else []
        for ((p, a), (q, b)), omit in segments:
            mates[a], mates[b] = b, a
            total += local(k, positions[p], positions[q], omit)
    tag = "start"
    visited = 0
    while True:
        tag = mates[tag]
        visited += 2
        if tag == "end":
            break
        tag = edges[tag]
    return total-1 if visited == len(mates) else None

if __name__ == "__main__":
    rows = [maximum(mask) for mask in range(32)]
    for i in range(0, 32, 8):
        print(i, rows[i:i+8])
    assert max(v for v in rows if v is not None) == 74
