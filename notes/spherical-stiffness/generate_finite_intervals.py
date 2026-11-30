from math import isqrt
from pathlib import Path

LO, HI = 1328, 396740
LIMIT = 402300
sieve = bytearray(b"\1") * (LIMIT + 1)
sieve[:2] = b"\0\0"
for i in range(2, isqrt(LIMIT) + 1):
    if sieve[i]:
        sieve[i * i :: i] = b"\0" * (((LIMIT - i * i) // i) + 1)
primes = [i for i in range(LIMIT + 1) if sieve[i]]

blocks = []
m = LO
while m <= HI:
    upper = (42 * m - 1) // 41 + 1
    p = max(p for p in primes if p <= upper)
    end = min(HI, p - 3)
    assert p > m + 2 and 41 * (p - 1) < 42 * m and end >= m
    blocks.append((m, end, p))
    m = end + 1

lines = [
    "import Mathlib",
    "",
    "/- Generated finite certificate. Recreate with generate_finite_intervals.py. -/",
    "",
    "set_option maxRecDepth 100000 in",
    "set_option maxHeartbeats 20000000 in",
    "theorem finite_interval_certificate :",
    "    ∀ m : ℕ, 1328 ≤ m → m ≤ 396740 →",
    "      ∃ p : ℕ, Nat.Prime p ∧ m + 2 < p ∧ 41 * (p - 1) < 42 * m := by",
    "  intro m hlo hhi",
]

counter = 0
def tree(items, indent):
    global counter
    if len(items) == 1:
        start, end, p = items[0]
        lines.append(" " * indent + f"refine ⟨{p}, by norm_num, by omega, by omega⟩")
        return
    mid = len(items) // 2
    pivot = items[mid - 1][1]
    tag = counter
    counter += 1
    lines.append(" " * indent + f"by_cases h{tag} : m ≤ {pivot}")
    lines.append(" " * indent + "·")
    tree(items[:mid], indent + 2)
    lines.append(" " * indent + "·")
    tree(items[mid:], indent + 2)

tree(blocks, 2)
lines += ["", "#print axioms finite_interval_certificate"]
Path(__file__).with_name("FiniteIntervals.lean").write_text("\n".join(lines) + "\n", encoding="utf-8")
print(f"wrote {len(blocks)} blocks")
