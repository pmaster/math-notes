"""Recompute A330070 using inclusive intervals of attainable sums."""
import heapq
import json
import math
from pathlib import Path


def add_term(intervals, t):
    combined = heapq.merge(intervals, ((lo+t, hi+t) for lo, hi in intervals))
    out = []
    for lo, hi in combined:
        if out and lo <= out[-1][1]+1:
            out[-1][1] = max(out[-1][1], hi)
        else:
            out.append([lo, hi])
    return [tuple(pair) for pair in out]


def next_term(terms, intervals):
    k = 2
    for lo, hi in intervals:
        if k > hi:
            continue
        while k < lo and any(k % p == 0 for p in terms):
            k += 1
        if k < lo:
            return k
        k = hi+1
    while any(k % p == 0 for p in terms):
        k += 1
    return k


def verify():
    terms, intervals = [], [(0, 0)]
    for _ in range(49):
        t = next_term(terms, intervals)
        terms.append(t)
        intervals = add_term(intervals, t)
    reference = json.loads(Path(__file__).with_name("terms.json").read_text())
    assert terms == reference
    factors = [5, 503, 1069, 154487]
    assert math.prod(factors) == terms[48] and len(set(factors)) == 4
    assert all(all(p % d for d in range(2, math.isqrt(p)+1)) for p in factors)
    print("49 exact greedy minima verified. Term 49 =", terms[48], "has 16 divisors.")


if __name__ == "__main__":
    verify()
