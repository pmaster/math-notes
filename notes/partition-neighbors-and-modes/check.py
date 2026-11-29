"""Check the three source sequences and the event inclusions by enumeration."""
from collections import Counter
from math import isqrt


def partitions(total, limit):
    if total == 0:
        yield ()
    for size in range(1, min(limit, total) + 1):
        for tail in partitions(total - size, size):
            yield (size,) + tail


expected = [
    [0,0,0,1,1,1,3,4,7,10,12,18,28,36,52,68,92,119,161,204,269,355,452],
    [0,1,2,2,4,4,7,9,13,17,24,32,43,58,75,97,130,167,212,274,346,438,556],
    [0,1,1,2,3,4,7,9,13,18,26,32,47,60,79,104,137,173,227,285,365,461,583],
]
for n in range(1, 36):
    counts = [0, 0, 0]
    for parts in partitions(n, n):
        freq = Counter(parts)
        equal = sum(x == y for x, y in zip(parts, parts[1:]))
        assert equal == len(parts) - len(freq)
        more = equal > len(freq)
        if not more:
            assert len(parts) <= isqrt(8*n)
        top = max(freq.values())
        modes = {j for j in freq if freq[j] == top}
        least_unique = modes == {min(parts)}
        one_maximal = 1 in modes
        if least_unique != one_maximal:
            assert 1 not in freq or (one_maximal and len(modes) > 1)
        for i, flag in enumerate((more, least_unique, one_maximal)):
            counts[i] += flag
    if n < len(expected[0]):
        assert counts == [row[n] for row in expected]
print("Checked the event inclusions through n=35 and three published prefixes through n=22.")
