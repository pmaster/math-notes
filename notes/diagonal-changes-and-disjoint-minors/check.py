"""Compare optimal diagonal rank with complementary-cut rank over the binary field."""
from itertools import combinations
from random import Random

def rank(columns):
    basis = {}
    for vector in columns:
        while vector:
            pivot = vector.bit_length()-1
            if pivot not in basis:
                basis[pivot] = vector
                break
            vector ^= basis[pivot]
    return len(basis)

def verify(matrix):
    size = len(matrix)
    half = size//2
    mask = (1<<size)-1
    minimum = min(rank(col ^ (d & (1<<i)) for i,col in enumerate(matrix))
                  for d in range(1<<size))
    maximum = max(rank(col & (mask ^ chosen) for i,col in enumerate(matrix) if chosen>>i & 1)
                  for subset in combinations(range(size),half)
                  for chosen in [sum(1<<i for i in subset)])
    assert minimum <= half + maximum,(matrix,minimum,half,maximum)

def exhaustive(size):
    entries = [(j,i) for j in range(size) for i in range(size) if j!=i]
    for mask in range(1<<len(entries)):
        matrix = [0]*size
        for k,(j,i) in enumerate(entries):
            matrix[j] |= (mask>>k & 1)<<i
        verify(matrix)
    return 1<<len(entries)

if __name__=="__main__":
    exact = sum(exhaustive(n) for n in (0,2,4))
    rng = Random(339713)
    for size in (6,8,10):
        for _ in range(100):
            verify([rng.randrange(1<<size) for _ in range(size)])
    print(f"All {exact} off-diagonal patterns in dimensions 0, 2 and 4 passed.")
    print("All 300 seeded matrices in dimensions 6, 8 and 10 passed.")
