"""Generate lower sets directly by legal one-word extensions."""
from functools import cache
from math import comb


@cache
def lower(w):
    i = w.find("1")
    stop = len(w) if i < 0 else i
    words = {w[:j] + "1" + w[j + 1:] for j in range(stop)}
    if i >= 0:
        words.add(w[:i] + w[i + 1:])
    return words


@cache
def upper(w):
    k = len(w) - len(w.lstrip("2"))
    words = {w[:j] + "1" + w[j:] for j in range(k + 1)}
    if k < len(w):
        words.add(w[:k] + "2" + w[k + 1:])
    return words


trees = [0, 1]
ideals = {frozenset()}
for size in range(16):
    assert len(ideals) == trees[size + 1]
    next_ideals = set()
    for ideal in ideals:
        candidates = {""} | {x for w in ideal for x in upper(w)}
        for x in candidates - ideal:
            if lower(x) <= ideal:
                next_ideals.add(ideal | {x})
    ideals = next_ideals
    n = size + 2
    trees.append(sum(trees[i] * comb(n-i-1, i-1)
                     for i in range(1, n//2 + 1)))
print("Direct lower-set counts agree for sizes 0 through 15.")
