"""Check sampled census entries by weighted colorings and literal tableau permutations."""

from itertools import permutations
from math import prod
import numpy as np

from search import compute, samples, transpose


def weighted_colorings(up, colors):
    n = len(up)
    chains = []
    for subset in range(1 << n):
        vertices = [i for i in range(n) if subset >> i & 1]
        if all(up[x] >> y & 1 for i, x in enumerate(vertices) for y in vertices[i+1:]):
            chains.append((subset, len(vertices)))
    counts = [1] + [0] * ((1 << n) - 1)
    for x in colors:
        other = [0] * len(counts)
        for s, num in enumerate(counts):
            if num:
                for t, size in chains:
                    if not s & t:
                        other[s | t] += num * x ** size
        counts = other
    return counts[-1]


def elementary_values(colors):
    e = [1] + [0] * len(colors)
    for x in colors:
        for i in reversed(range(1, len(e))):
            e[i] += x * e[i-1]
    return e


def literal_fillings(up, shape, words):
    n = len(up)
    less = np.array([[bool(row >> j & 1) for j in range(n)] for row in up])
    inc = ~(less | less.T | np.eye(n,dtype=bool))
    rows = []
    cursor = 0
    for size in shape:
        rows.append(list(range(cursor,cursor+size)))
        cursor += size
    cols = [[row[j] for row in rows if j < len(row)] for j in range(shape[0])]
    good = np.ones(len(words), dtype=bool)
    for col in cols:
        for a,b in zip(col,col[1:]):
            good &= less[words[:,a],words[:,b]]
    for row in rows:
        for a,b in zip(row,row[1:]):
            good &= ~less[words[:,b],words[:,a]]
    for a,b in zip(cols,cols[1:]):
        match = np.zeros(len(words),dtype=bool)
        for image in permutations(a,len(b)):
            works = np.ones(len(words),dtype=bool)
            for x,y in zip(image,b):
                works &= inc[words[:,x],words[:,y]]
            match |= works
        good &= match
    return int(good.sum())


if __name__ == '__main__':
    num = fills = evaluations = 0
    for a,b,t in [(3,3,5),(3,4,6),(4,4,2),(4,5,3)]:
        n = a+b+1
        words = np.array(list(permutations(range(n))),dtype=np.uint8) if n <= 9 else None
        for up in samples(a,b,t,724):
            exact = compute(up)
            for colors in (list(range(1,n+1)),[(-1)**i*(i+2) for i in range(n)]):
                e = elementary_values(colors)
                assert sum(v*prod(e[i] for i in shape) for shape,(v,_) in exact.items()) == weighted_colorings(up,colors)
                evaluations += 1
            if words is not None:
                for shape, (_,count) in exact.items():
                    assert literal_fillings(up,shape,words) == count
                    fills += 1
            num += 1
    print(f'{num} posets, {evaluations} weighted polynomial checks, {fills} literal tableau counts.')
