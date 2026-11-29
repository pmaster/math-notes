"""Independent verifier using the complement of the set of subset sums."""
import json
from pathlib import Path


def verify():
    terms = json.loads(Path(__file__).with_name("terms.json").read_text())
    holes = set()
    total = 0
    previous = []
    for term in terms:
        allowed = lambda x: x >= 2 and all(x % a for a in previous)
        first_inside = min((x for x in holes if allowed(x)), default=None)
        if first_inside is None:
            k = max(2, total + 1)
            while not allowed(k):
                k += 1
        else:
            k = first_inside
        assert k == term
        holes = ({h for h in holes if h < term}
                 | {term+h for h in holes if term+h > total}
                 | {h for h in holes if h-term in holes}
                 | set(range(total+1, term)))
        previous.append(term)
        total += term
    print("The complement algorithm independently recovered all", len(previous), "terms.")


if __name__ == "__main__":
    verify()
