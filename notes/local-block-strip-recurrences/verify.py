"""Verify the OEIS strip recurrences by integer vector identities."""

from itertools import product
import json
from pathlib import Path


def allowed(rule, a, b, c, d):
    if rule == "singular":
        return a*d == b*c
    if rule == "nonsingular":
        return a*d != b*c
    if rule == "diag-equal":
        return a == d or b == c
    if rule == "squared-edges":
        return (a-b)**2 + (b-d)**2 + (d-c)**2 + (c-a)**2 == 2
    if rule == "sums-3-6-9":
        return a+b+c+d in (3, 6, 9)
    if rule == "sums-2-4-6":
        return a+b+c+d in (2, 4, 6)
    if rule == "three-values":
        return len({a,b,c,d}) == 3
    raise ValueError(rule)


def verify(ident, case):
    q = case["alphabet"]
    width = case["width"]
    rule = case["rule"]
    coefficients = case["recurrence"]
    order = len(coefficients)
    rows = list(product(range(q), repeat=width))
    row_index = {r: i for i, r in enumerate(rows)}
    possible = {(a,b,c): [d for d in range(q) if allowed(rule,a,b,c,d)]
                for a,b,c in product(range(q), repeat=3)}

    def successors(upper):
        partial = [(v,) for v in range(q)]
        for a,b in zip(upper, upper[1:]):
            partial = [lower+(d,) for lower in partial
                       for d in possible[a,b,lower[-1]]]
        return [row_index[r] for r in partial]

    edges = [successors(r) for r in rows]

    # V[n][u] counts (n+1)-row strips with u as the first row.
    vectors = [[1]*len(rows)]
    for _ in range(max(order+1, 4)):
        v = vectors[-1]
        vectors.append([sum(v[t] for t in successors) for successors in edges])
    divisor = case.get("divisor", 1)
    assert all(sum(v) % divisor == 0 for v in vectors[1:]), ident
    terms = [sum(v)//divisor for v in vectors]
    assert terms[1:5] == case["source_values"], ident

    # The vector identity at n=order+1 propagates under multiplication by T.
    for u in range(len(rows)):
        rhs = sum(c*vectors[order-j][u] for j,c in enumerate(coefficients))
        assert vectors[order+1][u] == rhs, (ident, rows[u])

    if "numerator" in case:
        denominator = [1] + [-c for c in coefficients]
        numerator = [0] + [
            sum(denominator[j]*terms[n-j] for j in range(n))
            for n in range(1, order+1)]

        def multiply(a, b):
            values = [0]*(len(a)+len(b)-1)
            for j, x in enumerate(a):
                for k, y in enumerate(b):
                    values[j+k] += x*y
            while values and values[-1] == 0:
                values.pop()
            return values

        assert multiply(numerator, case["denominator"]) == multiply(
            denominator, case["numerator"]), ident
    print(f"{ident}  {len(rows):4} states  order {order:2}  first terms {terms[1:5]}")


if __name__ == "__main__":
    cases = json.loads(Path(__file__).with_name("cases.json").read_text())
    for ident, case in cases.items():
        verify(ident, case)
