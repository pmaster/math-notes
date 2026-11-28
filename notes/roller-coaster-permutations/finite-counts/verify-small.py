"""Enumerate all permutations and all their subsequences independently, for n <= 7."""
from itertools import combinations, permutations
import subprocess
import sys


def direct(n):
    selections = [s for k in range(3, n+1) for s in combinations(range(n), k)]
    best, count = -1, 0
    for perm in permutations(range(n)):
        score = len(selections)
        for positions in selections:
            for i, j, k in zip(positions, positions[1:], positions[2:]):
                score += (perm[i] < perm[j]) != (perm[j] < perm[k])
        if score > best:
            best, count = score, 1
        elif score == best:
            count += 1
    return n, best, count


if __name__ == "__main__":
    for n in range(3, 8):
        expected = direct(n)
        for program in sys.argv[1:]:
            row = tuple(map(int, subprocess.check_output([program, str(n)], text=True).split()))
            if row != expected:
                raise ValueError(f"{program}: expected {expected}, got {row}")
        print(*expected)
