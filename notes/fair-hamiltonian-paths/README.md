# Fair Hamiltonian paths in Cayley graphs

Peter Master with OpenAI Codex, November 28, 2026.

The [mathematical note](proof.md) proves equal arc coverage for finite Dedekind groups. Its final corollary proves equal edge coverage for conjugation-invariant, inverse-closed generating sets of finite nilpotent groups, using Lipman's Hamiltonian path theorem. The unrestricted conjecture for vertex-transitive graphs remains open.

The three Lean files verify parts of the argument.

- `CosetPath.lean` proves that the normal cyclic-quotient construction lists each group element once, that left translation preserves each within-block label, and that each join uses the prescribed new generator.
- `IntegerBalance.lean` proves that the bounded integer scheduling procedure repeats an imbalance state and yields a nonempty interval of choices with equal label totals.
- `FairCounts.lean` proves the arithmetic prefix bound and summation by parts. Its theorem `fair_paths_from_orderings` produces a finite fair list of paths from the existence of a realizing path with strict excess in each nonempty proper prefix. The formal parameter `Path` can be any type, so only actual members of that type are used in the resulting list.

The induction over all generators that joins the coset construction to the prefix-count hypothesis, averaging over translations, and the nilpotent-group corollary are proved in the mathematical note. They have not been formalized here.

Run `python verify.py` with Python 3. It directly checks directed paths and individual arc multiplicities for every generating subset of the quaternion group of order eight and of the group C₂ × C₄. It also verifies three examples on Q₈ × C₃. Its quaternion encoding is 4s + 2x + y for the element (−1)ˢiˣjʸ. In a direct product with C₃ the pair (q,c) is encoded as 3q + c, with c written additively. Thus labels 1, 3 and 6 in the 60-path example mean (1,1), (j,0) and (i,0), respectively.

From this note’s directory, run `python check_lean.py ../..` with Lake on the executable search path. It compiles the three modules and prints the axioms of their main theorems. Compilation output goes to a temporary directory.
