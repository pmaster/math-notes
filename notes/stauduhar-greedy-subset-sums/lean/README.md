# Lean proof of the counterexample

`Proof.lean` proves `OMA.disproof`, the negation of the exact A330070 statement formalized by Sudharsan Rajendiran. The proof also establishes the 49th term and its exact divisor count in `A330070Packed.value49` and `A330070Packed.exact_divisors`. [Canonical statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a330070.lean)

Use Lean 4.33.1 with the mathlib revision pinned in the canonical repository. From the root of that Lean project, copy `Statement.lean` to `OMAStatements/S_oeis_a330070.lean` and run the following commands after installing the project dependencies.

~~~sh
mkdir -p .lake/build/lib/lean/OMAStatements
lake env lean -o .lake/build/lib/lean/OMAStatements/S_oeis_a330070.olean OMAStatements/S_oeis_a330070.lean
lake env lean -j1 /path/to/Proof.lean
~~~

The original conjecture in the statement file is used only for its type. The proof constructs a sequence satisfying the full greedy definition, verifies each of its first 49 minima, and contradicts the conjectured divisor count. To audit the formal dependencies, append `#print axioms OMA.disproof` to a copy of the proof. The expected list is `propext`, `Classical.choice`, and `Quot.sound`.
