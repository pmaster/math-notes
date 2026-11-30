"""Independent audit of the finite bridge in worker/finite.py.

This file deliberately has no import from worker/finite.py or worker/local.py.
It recomputes the prime list, divisor-pair certificate, and finite-field
splitting test from the displayed formulas.
"""
from bisect import bisect_left
from hashlib import sha256
from math import comb, isqrt
import json
from pathlib import Path


def primes_up_to(limit):
    sieve = bytearray(b"\1") * (limit + 1)
    sieve[:2] = b"\0\0"
    for i in range(2, isqrt(limit) + 1):
        if sieve[i]:
            sieve[i * i :: i] = b"\0" * (((limit - i * i) // i) + 1)
    return [i for i in range(limit + 1) if sieve[i]]


def coeffs(n, e, H, p):
    out, num, den = [], 1, 1
    for r in range(n + 1):
        if r:
            i = r - 1
            num = num * (H + 2 * i) % p
            den = den * (1 + 2 * e + 2 * i) % p
        out.append(((-1 if r & 1 else 1) * comb(n, r) * num * pow(den, -1, p)) % p)
    return out


def divide_root(poly, root, p):
    q = [poly[0] % p]
    for a in poly[1:-1]:
        q.append((a + root * q[-1]) % p)
    return q if (poly[-1] + root * q[-1]) % p == 0 else None


def splits(poly, p):
    rem = poly[:]
    for root in range(p):
        while len(rem) > 1:
            q = divide_root(rem, root, p)
            if q is None:
                break
            rem = q
    return len(rem) == 1


def direct_candidates(n, e, p):
    bad = set()
    for j in range(2, n + 1):
        if (p - 1) % j:
            bad.add((-2 * (n - j)) % p)
            bad.add((1 + 2 * e + 2 * (n - j)) % p)
    return [H for H in range(p) if H not in bad and splits(coeffs(n, e, H, p), p)]


def simple(n, e, p):
    N = (p - 1) // 2 - e
    q = N - n
    return q >= 1 and n > 2 * q + 3 and 21 * (n - q) > 10 * (p - 1)


def divisor_certificate(n, e, p):
    N = (p - 1) // 2 - e
    q = N - n
    if q < 1 or n <= 2 * q + 3:
        return False
    for i in range(N + 1):
        j0, j1 = max(0, n - i), max(0, i - q)
        if (j0 <= 1 or (p - 1) % j0 == 0) and (j1 <= 1 or (p - 1) % j1 == 0):
            return False
    return True


def main():
    lo, hi, prime_limit = 11, 396740, 400000
    primes = primes_up_to(prime_limit)
    tally, max_m, extras = {}, {}, []
    for m in range(lo, hi + 1):
        n, e = divmod(m, 2)
        k = bisect_left(primes, 2 * n + 2 * e + 3)
        if simple(n, e, primes[k]):
            kind = "simple"
        else:
            found = False
            last_p = None
            for p in primes[k:k + 16]:
                last_p = p
                if n <= p - 2 * n + 2:
                    break
                if divisor_certificate(n, e, p):
                    found = True
                    break
            # Match the worker's endpoint logic: the terminating p is still
            # tested by divisor_certificate after the loop breaks.
            if not found and last_p is not None and divisor_certificate(n, e, last_p):
                found = True
            if found:
                kind = "divisors"
            else:
                found_direct = False
                for p in primes[bisect_left(primes, 2 * n + 2 * e):k + 32]:
                    if not direct_candidates(n, e, p):
                        extras.append((m, p))
                        found_direct = True
                        break
                if not found_direct:
                    raise ArithmeticError(m)
                kind = "direct"
        tally[kind] = tally.get(kind, 0) + 1
        max_m[kind] = m
    payload = {"range": [lo, hi], "prime_limit": prime_limit,
               "tally": tally, "max_m": max_m, "direct_exceptions": extras,
               "verifier_sha256": sha256(Path(__file__).read_bytes()).hexdigest()}
    out = Path(__file__).with_name("finite-bridge-audit.json")
    out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(payload, indent=2))


if __name__ == "__main__":
    main()
