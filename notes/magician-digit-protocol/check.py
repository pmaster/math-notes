from itertools import combinations, product


def make_decoder(base, count):
    """Map a revealed position and digit to all the positions now known."""
    split = base // 2
    palettes = (range(split), range(split, base))
    special = {}
    for start in range(count):
        for kind, palette in enumerate(palettes):
            word = [base - 1] * count
            for offset, digit in enumerate(palette):
                word[(start + offset) % count] = digit
            special[start, kind] = tuple(word)
    exceptional = set(special.values())
    assert len(exceptional) == 2 * count
    ordinary = [w for w in product(range(base), repeat=count) if w not in exceptional]
    rules = {}
    for pos in range(base**count):
        for digit in range(base):
            if pos >= 2 * count:
                known = dict(enumerate(ordinary[pos - 2 * count]))
            elif pos >= count:
                start = pos - count
                kind = int(digit < split)
                known = dict(enumerate(special[start, kind]))
            else:
                kind = int(digit >= split)
                offset = digit - palettes[kind].start
                start = (pos - offset) % count
                known = dict(enumerate(special[start, kind]))
                assert known[pos] == digit
                known[count + start] = digit
            known[pos] = digit
            assert len(known) == count + 1
            rules[pos, digit] = known
    return rules


def check(base, count, exhaustive=False):
    rules = make_decoder(base, count)
    for left, right in combinations(rules.values(), 2):
        assert any(left[k] != right[k] for k in left.keys() & right.keys())
    assert len(rules) == base ** (count + 1)
    if exhaustive:
        for word in product(range(base), repeat=base**count):
            matches = sum(
                all(word[k] == v for k, v in rules[pos, digit].items())
                for pos, digit in enumerate(word)
            )
            assert matches == 1
    print(f"b={base}, n={count}: {len(rules)} disjoint message cylinders")


if __name__ == "__main__":
    check(3, 2, exhaustive=True)
    for parameters in [(4, 2), (3, 3), (5, 3), (6, 3)]:
        check(*parameters)
