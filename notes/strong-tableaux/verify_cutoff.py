"""Check the cutoff by direct color and tableau counts for labeled bipartite boards."""

from itertools import combinations, permutations
from math import comb
from random import Random
import numpy as np


def verify_board(n, a, board, orders):
    j_max = n // 2
    # A strict comparison is always a cross-level edge, directed upwards.
    less = np.zeros((n, n), dtype=bool)
    for u in range(a):
        for v in range(a, n):
            less[u, v] = bool(board >> (u * (n - a) + v - a) & 1)
    comparable = less | less.T
    incompar = ~comparable & ~np.eye(n, dtype=bool)

    # Fixed colors 1,...,j occur twice, each remaining color only once.
    # Encode a coloring by a permutation of its color classes, putting each
    # double class in its unique increasing order. There is no multiplicity.
    monomial = [len(orders)]
    proper = np.ones(len(orders), dtype=bool)
    for j in range(1, j_max + 1):
        proper &= less[orders[:, 2*j - 2], orders[:, 2*j - 1]]
        monomial.append(int(proper.sum()))
    coefficients = [0] * (j_max + 1)
    for k in reversed(range(j_max + 1)):
        coefficients[k] = monomial[k] - sum(
            comb(n - 2*k, j - k) * coefficients[j]
            for j in range(k + 1, j_max + 1)
        )

    # A nonzero monomial at k is exactly a proper coloring with k disjoint
    # two-vertex chains. Test the induced 2+1 condition directly on triples.
    nu = max(k for k, count in enumerate(monomial) if count)
    has_two_plus_one = any(
        sum(int(comparable[u, v]) for u, v in combinations(triple, 2)) == 1
        for triple in combinations(range(n), 3)
    )

    tableau_counts = []
    for j in range(j_max + 1):
        width = n - j
        valid = np.ones(len(orders), dtype=bool)
        # Place each permutation in two rows. Check every defining condition,
        # enumerating all injections between each pair of neighboring columns.
        cols = [[c, width + c] if c < j else [c] for c in range(width)]
        for c in range(j):
            valid &= less[orders[:, c], orders[:, width + c]]
        for row in (range(width), range(width, n)):
            for left, right in zip(row, row[1:]):
                valid &= ~less[orders[:, right], orders[:, left]]
        for left, right in zip(cols, cols[1:]):
            possible = np.zeros(len(orders), dtype=bool)
            for targets in permutations(left, len(right)):
                one_map = np.ones(len(orders), dtype=bool)
                for xi, yi in zip(right, targets):
                    one_map &= incompar[orders[:, xi], orders[:, yi]]
                possible |= one_map
            valid &= possible
        strong = int(valid.sum())
        tableau_counts.append(strong)
        predicted = has_two_plus_one and j < nu and n - 2*j >= 3
        assert coefficients[j] >= strong, (n, a, board, j, coefficients[j], strong)
        assert (coefficients[j] > strong) == predicted, (
            n, a, board, j, coefficients[j], strong, nu, has_two_plus_one
        )
    return coefficients, tableau_counts


if __name__ == "__main__":
    rng = Random(250902841)
    cases = comparisons = strict = 0
    for n in range(9):
        # orders at n=0 consists of the unique empty permutation.
        orders = np.array(list(permutations(range(n))), dtype=np.intp)
        at_n = 0
        for a in range(n // 2 + 1):
            size = a * (n - a)
            if n <= 7:
                boards = range(1 << size)
            else:
                boards = sorted({0, (1 << size) - 1,
                                 *(rng.randrange(1 << size) for _ in range(24))})
            for board in boards:
                coefficients, strong = verify_board(n, a, board, orders)
                cases += 1
                at_n += 1
                comparisons += len(strong)
                strict += sum(x > y for x, y in zip(coefficients, strong))
        print(f"n={n}, boards={at_n}", flush=True)
    print(f"{cases} boards, {comparisons} shape comparisons, {strict} strict, 0 failures")
