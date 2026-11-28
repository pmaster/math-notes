"""Replay the 24-step policy with Python 3.10+ and integer arithmetic."""
from fractions import Fraction
from pathlib import Path


def main():
    n = 24
    data = Path(__file__).with_name("policy.tsv").read_text(encoding="ascii")
    entries = [line.split() for line in data.splitlines()]
    masks = [int(word, 16) for word, _ in entries]
    weights = [int(weight) for _, weight in entries]
    assert len(masks) == len(set(masks)) == 2487
    assert all(2**23 <= word < 2**24 and word.bit_count() == 12 for word in masks)
    assert min(weights) > 0 and sum(weights) == 99999987

    # The private fair reflections double the sample space.
    masks += [((1 << n) - 1) ^ word for word in masks]
    weights *= 2
    pairs = (1 << len(masks)) - 1
    alive = [pairs] * len(masks)
    up_steps = [0] * len(masks)
    bits = [sum(1 << j for j, w in enumerate(weights) if (w >> b) & 1)
            for b in range(max(weights).bit_length())]
    survival = [sum(weights)**2]

    for t in range(n):
        by_height = [0] * (t + 2)
        for j, word in enumerate(masks):
            up_steps[j] += (word >> (n - 1 - t)) & 1
            by_height[up_steps[j]] |= 1 << j
        for h in reversed(range(t + 1)):
            by_height[h] |= by_height[h + 1]
        total = 0
        for i, w in enumerate(weights):
            # Up-step counts compare displacements at a fixed time.
            alive[i] &= by_height[up_steps[i]]
            right_mass = sum((alive[i] & mask).bit_count() << b
                             for b, mask in enumerate(bits))
            total += w * right_mass
        survival.append(total)

    answer = Fraction(sum(survival[:-1]), survival[0] - survival[-1])
    assert answer == Fraction(6073201717256563, 1427981319870299)
    assert answer < Fraction(8502716049883161287, 1999178267027596331)
    print(f"{answer} = {float(answer):.15f}")


if __name__ == "__main__":
    main()
