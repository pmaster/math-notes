"""Compare published values with an independent enumeration by columns."""

from functools import lru_cache
from itertools import product
import json
from pathlib import Path


def legal(cells, rule):
    # Cells run clockwise, starting at the upper left.
    a,b,d,c = cells
    if rule in ("singular","nonsingular"):
        return (a*d-b*c == 0) == (rule == "singular")
    if rule == "diag-equal":
        return cells[0] == cells[2] or cells[1] == cells[3]
    if rule == "squared-edges":
        return sum((x-y)**2 for x,y in zip(cells, cells[1:]+cells[:1])) == 2
    if rule == "three-values":
        return len(frozenset(cells)) == 3
    if rule == "sums-3-6-9":
        return sum(cells) % 3 == 0 and 0 < sum(cells) < 12
    if rule == "sums-2-4-6":
        return sum(cells) % 2 == 0 and 0 < sum(cells) < 8
    raise ValueError(rule)


@lru_cache(None)
def powers(q, height, rule):
    columns = list(product(range(q), repeat=height))
    neighbors = []
    for u in columns:
        neighbors.append([i for i,v in enumerate(columns)
                          if all(legal((a,b,d,c),rule)
                                 for a,b,c,d in zip(u,v,u[1:],v[1:]))])
    # Width 8 suffices for every instance in cases.json.
    v = [1]*len(columns)
    totals = [0,sum(v)]
    for _ in range(7):
        v = [sum(v[j] for j in row) for row in neighbors]
        totals.append(sum(v))
    return totals


if __name__ == "__main__":
    cases = json.loads(Path(__file__).with_name("cases.json").read_text())
    for ident,c in cases.items():
        for n,expected in enumerate(c["source_values"],1):
            total = powers(c["alphabet"],n+1,c["rule"])[c["width"]]
            assert total == c.get("divisor",1)*expected, (ident,n)
    print("Independent column enumeration matched all 108 published terms.")
