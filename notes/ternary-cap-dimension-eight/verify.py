"""Verify the profile inequality and its summed contradiction with exact integers."""
from math import comb


def exceptional(triple):
    return next(k for i, k in enumerate(triple)
                if triple[(i + 1) % 3] % 3 == triple[(i + 2) % 3] % 3)


def main():
    size, maximum = 764, 288
    tested = 0
    sharp = []
    for a in range(size - 2 * maximum, size // 3 + 1):
        for b in range(a, maximum + 1):
            c = size - a - b
            if not b <= c <= maximum:
                continue
            parts = (a, b, c)
            t = exceptional(parts)
            pairs = sum(comb(s, 2) for s in parts)
            triples = sum(comb(s, 3) for s in parts)
            slack = 46_064_424 - 728 * pairs + 3 * triples - 17 * t
            if slack < 0:
                raise ArithmeticError((parts, slack))
            if slack == 0:
                sharp.append(parts)
            tested += 1
    directions = (3**8 - 1) // 2
    pairs = comb(size, 2) * ((3**7 - 1) // 2)
    triples = comb(size, 3) * ((3**6 - 1) // 2)
    upper = 46_064_424 * directions - 728 * pairs + 3 * triples
    lower = 17 * size * ((3**7 - 1) // 2)
    if tested != 884 or lower <= upper:
        raise ArithmeticError((tested, lower, upper))
    print(f"All {tested} triples pass. Equality cases: {sharp}")
    print(f"Scaled incidence lower bound {lower:,}; upper bound {upper:,}; gap {lower-upper:,}.")


if __name__ == "__main__":
    main()
