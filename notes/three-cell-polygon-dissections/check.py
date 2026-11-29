"""Enumerate the marked dissections up to actual vertex rotations."""
from itertools import combinations
from math import lcm


def faces(boundary, diagonal):
    a,b = sorted(boundary.index(i) for i in diagonal)
    return boundary[a:b+1], boundary[b:]+boundary[:a+1]


def count(n):
    diagonals = [(i,j) for i,j in combinations(range(n),2) if 1<j-i<n-1]
    seen = set()
    for ab,cd in combinations(diagonals,2):
        outer = faces(list(range(n)),ab)
        for i,face in enumerate(outer):
            if set(cd)<=set(face):
                parts = [outer[1-i],*faces(face,cd)]
                break
        else:
            continue
        for mark in parts:
            orbit = []
            for shift in range(n):
                def rotate(values):
                    return tuple(sorted((v+shift)%n for v in values))
                orbit.append((tuple(sorted([rotate(ab),rotate(cd)])),rotate(mark)))
            seen.add(min(orbit))
    return len(seen)


for n in range(5,16):
    cubic = (n-4)*(2*n*n-4*n-5+(-1)**n)//8
    cumulative = sum((n-4-k)*(3+lcm(k,2)) for k in range(n-4))
    assert count(n) == cubic == cumulative
print("All rotation orbits, the cubic and the cumulative formula agree for n=5 through 15.")
