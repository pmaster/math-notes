# A Lean proof for the Lyndon-word Euler transform

Peter Master with OpenAI Codex, November 28, 2026.

The proof counts multisets of binary Lyndon words of a given total length whose members each start with exactly $k$ zeros. It covers every $k\ge1$ and every total length, including zero. The resulting numbers count bounded compositions, with an explicit shift for $k\ge2$. [Mathematical argument](../README.md) · [A349802](https://oeis.org/A349802)

`Proof.lean` proves the theorem stated in `Statement.lean`. It constructs the unique factorization of a binary word into weakly descending Lyndon factors and uses that factorization to identify the multisets with lists of zero-run lengths. A one-letter factor consisting of a zero can occur only when $k=1$. Its multiplicity supplies the number of initial unit parts in the resulting composition.

The lexicographic lemmas at the start of the proof are adapted from the Atlas formalization of the Witt multigrading by Meta Platforms, Inc. and affiliates. Its license accompanies this file. [Upstream Lean source](https://github.com/facebookresearch/atlas-lean/blob/64e9ac499f3a322085b1f664ebe1154dbd624281/MathlibExt/Algebra/Lie/WittMultigradedDimension.lean)

## Reproduce

Use the Mathlib environment of the formal-conjectures commit below, which pins Lean 4.33.1. With this directory as the working directory, set `FC` to that checkout's absolute path and run the following POSIX shell commands. [Pinned environment](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

```sh
here=$(pwd)
mkdir -p OMAStatements
cp Statement.lean OMAStatements/S_oeis_a349802.lean
cd "$FC"
lake env lean --root="$here" -o "$here/OMAStatements/S_oeis_a349802.olean" "$here/OMAStatements/S_oeis_a349802.lean"
lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean --root="$1" -o "$1/Proof.olean" "$1/Proof.lean"' sh "$here"
printf 'import Proof\n#print axioms OMA.solution\n' > "$here/Audit.lean"
lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean --root="$1" "$1/Audit.lean"' sh "$here"
```

The statement declares the conjecture with a placeholder. The proof uses its type. The proof's axiom report lists `propext`, `Classical.choice`, and `Quot.sound`.
