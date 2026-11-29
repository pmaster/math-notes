from itertools import combinations_with_replacement
from math import isqrt


def is_prime(n):
    return n >= 2 and all(n % d != 0 for d in range(2, isqrt(n) + 1))


def check(limit):
    candidates = []
    for n in range(2, limit):
        digits = str(n)
        if digits == digits[::-1] and "1" not in digits and is_prime(n):
            candidates.append(n)
    observed = set()
    count = 0
    for p, q in combinations_with_replacement(candidates, 2):
        digits = str(p * q)
        if digits == digits[::-1]:
            count += 1
            observed.update((p, q))
    predicted = {p for p in candidates if set(str(p)) <= set("0234")}
    assert predicted == observed
    print(f"{count} unordered qualifying pairs among {len(candidates)} candidate primes")
    print(f"{len(observed)} different prime factors below {limit}: {sorted(observed)}")


if __name__ == "__main__":
    check(1_000_000)
