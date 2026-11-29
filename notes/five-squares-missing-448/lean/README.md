# Kernel proof of the five-square omission

Peter Master with OpenAI Codex, November 2026.

`Proof.lean` proves the statement for every nonnegative integer. The statement counts nondecreasing five-tuples of roots. The proof identifies these tuples with multisets and computes numbers of representations using a base-2⁴⁰ integer whose digits are their multiplicities. Through 29,791 it checks the five-square counts directly. For the middle range it appends one root to at least 449 four-square representations. From 1536² on, Lagrange’s four-square theorem gives one five-square representation for each of 449 distinct largest roots. This proof path uses only Lagrange’s existence theorem about four squares. The [short mathematical proof](../README.md) uses Jacobi’s counting formula.

Use Lean 4.33.1 with mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Copy `Statement.lean` to `OMAStatements/S_oeis_a295159.lean` in the Lean project, then run the following commands.

```sh
mkdir -p .lake/build/lib/lean/OMAStatements
lake env lean -o .lake/build/lib/lean/OMAStatements/S_oeis_a295159.olean OMAStatements/S_oeis_a295159.lean
lake env lean -j1 /path/to/Proof.lean
```

Appending `#print axioms OMA.solution` to the proof prints `propext`, `Classical.choice`, and `Quot.sound`.
