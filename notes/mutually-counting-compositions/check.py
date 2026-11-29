"""Iterate the composition transform on bounded prefixes, with proven sufficient cutoffs."""
def counts(parts, limit):
    values = [1]
    for n in range(1, limit+1):
        values.append(sum(values[n-j] for j in parts if 1 <= j <= n))
    return values[1:]


def image(parts, cutoff):
    # With 1 and 2 available, counts(n) > n from n=4, and stay increasing.
    assert {1, 2} <= parts and cutoff >= 4
    return {x for x in counts(parts, cutoff) if x <= cutoff}


K = 256
A = [1,2,4,7,13,25,46,86,161,301,562,1051,1964,3670,6859,12819,23956,44772,83673]
B = [1,2,3,6,10,18,32,57,101,179,318,564,1002,1778,3157,5604,9949,17661,31352,55657]
for seed in [{1,2}, {1,2,3}, set(range(1,K+1)), {1,2,4,8,16,32,64}]:
    part = seed
    for _ in range(10):
        part = image(part,K)
    other = image(part,K)
    assert image(other,K) == part
    first,second = (part,other) if 3 in part else (other,part)
    assert counts(first,len(A)) == A
    computed = counts(second,len(B))
    assert computed[:15] == B[:15]
    assert computed[15:] == [5603,9947,17656,31342,55635]
    assert computed[15] != B[15]
from itertools import combinations
direct = 0
for cuts_count in range(16):
    for cuts in combinations(range(1,16),cuts_count):
        ends = (0,) + cuts + (16,)
        if all(y-x in {1,2,4,7,13} for x,y in zip(ends,ends[1:])):
            direct += 1
assert direct == 5603
assert counts({1},256) == [1]*256
print("The first conflicting published term is B(16). Counted 5,603 twice.")
