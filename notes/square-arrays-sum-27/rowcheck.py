"""Count arrays of small sizes from the individual rows, using integer arithmetic."""
from collections import Counter
from itertools import product

SQUARES = (0, 1, 4, 9, 16, 25)


def count(n):
    # Two adjacent rows are determined by the upper row and the first lower entry.
    neighbors = {}
    for top in product(SQUARES, repeat=n):
        options = []
        for first in SQUARES:
            bottom = [first]
            for j in range(1, n):
                entry = 27 - top[j - 1] - top[j] - bottom[-1]
                if entry not in SQUARES:
                    break
                bottom.append(entry)
            if len(bottom) == n:
                options.append(tuple(bottom))
        if options:
            neighbors[top] = options
    counts = dict.fromkeys(neighbors, 1)
    for _ in range(n - 1):
        following = Counter()
        for top, multiplicity in counts.items():
            for bottom in neighbors[top]:
                following[bottom] += multiplicity
        counts = following
    return sum(counts.values())


if __name__ == "__main__":
    values = [count(n) for n in range(2, 8)]
    assert values == [28, 88, 180, 412, 772, 1684]
    print(values)
