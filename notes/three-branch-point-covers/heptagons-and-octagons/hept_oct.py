"""Construct monodromy with cusp widths 7 and 8. Requires Python 3.10 or later."""

import argparse
from collections import Counter
from dataclasses import dataclass
from itertools import product
import json
from pathlib import Path


# Counts are (number of heptagons, number of octagons, fixed by a, fixed by b).
MOVES = ((12, 0, 0, 0), (0, 6, 0, 0), (4, 4, 0, 0),
         (6, 0, 2, 0), (4, 0, 0, 1), (0, 3, 2, 0), (0, 4, 0, 2))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def admissible(counts):
    p, q, f, g = counts
    numerator = p + 2*q + 12 - 3*f - 4*g
    return min(counts) > 0 and numerator >= 0 and numerator % 12 == 0


def reductions(counts):
    for step in MOVES:
        smaller = tuple(x-y for x, y in zip(counts, step))
        if admissible(smaller):
            yield smaller, step


def cycle_lengths(permutation):
    n = len(permutation)
    require(sorted(permutation) == list(range(n)), 'invalid permutation')
    seen = set()
    lengths = Counter()
    for start in range(n):
        if start in seen:
            continue
        length = 0
        i = start
        while i not in seen:
            seen.add(i)
            length += 1
            i = permutation[i]
        lengths[length] += 1
    return lengths


def connected(a, b, omitted=()):
    reached = {0}
    queue = [0]
    while queue:
        i = queue.pop()
        neighbors = (b[i],) if i in omitted else (a[i], b[i])
        for j in neighbors:
            if j not in reached:
                reached.add(j)
                queue.append(j)
    return len(reached) == len(a)


@dataclass
class Diagram:
    a: list
    b: list
    mark: int

    def third(self):
        c = [0] * len(self.a)
        for i in range(len(c)):
            c[self.a[self.b[i]]] = i
        return c

    def verify(self, counts, removable=False):
        p, q, f, g = counts
        n = 7*p + 8*q
        require(n == len(self.a) == len(self.b), 'wrong degree')
        require((n-f) % 2 == 0 and (n-g) % 3 == 0, 'incompatible cycle counts')
        require(cycle_lengths(self.a) == Counter({1: f, 2: (n-f)//2}), 'wrong first partition')
        require(cycle_lengths(self.b) == Counter({1: g, 3: (n-g)//3}), 'wrong second partition')
        c = self.third()
        require(cycle_lengths(c) == Counter({7: p, 8: q}), 'wrong third partition')
        require(all(self.a[self.b[c[i]]] == i for i in range(n)), 'product differs from identity')
        require(connected(self.a, self.b), 'diagram disconnected')
        u = self.mark
        require(0 <= u < n, 'mark outside diagram')
        v = self.a[u]
        w = u
        for _ in range(3):
            w = self.a[self.b[w]]
        require(w == v and u != v, 'invalid mark')
        if removable:
            require(connected(self.a, self.b, (u, v)), 'marked edge disconnects module')


def join(left, right):
    offset = len(left.a)
    a = left.a + [v + offset for v in right.a]
    b = left.b + [v + offset for v in right.b]
    u, s = left.mark, offset + right.mark
    v, t = a[u], a[s]
    a[u], a[t], a[s], a[v] = t, u, v, s
    return Diagram(a, b, u)


def read_fixtures():
    data = json.loads(Path(__file__).with_name('fixtures.json').read_text(encoding='utf-8'))
    tables = []
    for name in ('seeds', 'modules'):
        table = {}
        for row in data[name]:
            key = tuple(row['counts'])
            a, g = row['a'], key[3]
            n = len(a)
            b = list(range(n))
            for i in range(0, n-g, 3):
                b[i:i+3] = (i+1, i+2, i)
            diagram = Diagram(a, b, row['mark'])
            diagram.verify(key, removable=(name == 'modules'))
            require(key not in table, 'duplicate fixture')
            table[key] = diagram
        tables.append(table)
    seeds, modules = tables
    box = product(range(1, 13), range(1, 7), range(1, 13), range(1, 10))
    minimal = {key for key in box if admissible(key) and not any(reductions(key))}
    require(set(seeds) == minimal, 'seed set differs from irreducible profiles')
    require(set(modules) == set(MOVES), 'module set differs from reduction steps')
    return seeds, modules


def construct(counts, seeds, modules):
    require(admissible(counts), 'counts must be positive and give a nonnegative integer genus')
    current = counts
    steps = []
    while current not in seeds:
        smaller, step = next(reductions(current))
        steps.append(step)
        current = smaller
    result = seeds[current]
    for step in reversed(steps):
        result = join(result, modules[step])
    result.verify(counts)
    return result


def self_check(seeds, modules):
    for k, seed in seeds.items():
        for m, module in modules.items():
            joined = tuple(x+y for x, y in zip(k, m))
            join(seed, module).verify(joined)
    checked = 0
    for p, q in product(range(1, 23), range(1, 16)):
        budget = p + 2*q + 12
        for f, g in product(range(1, budget//3 + 1), range(1, budget//4 + 1)):
            key = (p, q, f, g)
            if admissible(key):
                construct(key, seeds, modules)
                checked += 1
    print(f'{len(seeds)} seeds, {len(modules)} removable modules, '
          f'{len(seeds)*len(modules)} single joins, {checked} admissible profiles reconstructed.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('counts', nargs='*', type=int, help='give p q f g to emit a witness')
    arguments = parser.parse_args()
    seeds, modules = read_fixtures()
    if not arguments.counts:
        self_check(seeds, modules)
    elif len(arguments.counts) == 4:
        result = construct(tuple(arguments.counts), seeds, modules)
        print(json.dumps({'a': result.a, 'b': result.b, 'c': result.third()}))
    else:
        parser.error('give p q f g or no arguments')
