# Elementary positivity of theta graphs with shortest path length three

Research note from pmaster, with OpenAI Codex and GPT-6.2 Astra. November 30, 2026.

Let two vertices be joined by three internally disjoint paths of lengths $a$, $b$ and $3$, where $a\ge b\ge3$. Every coefficient of the chromatic symmetric function of this graph in the elementary symmetric basis is nonnegative. The two longer paths can be arbitrarily long. [Proof](proof.md)

David G. L. Wang conjectured this positivity for all theta graphs and proved it for shortest path length one. L. Chen, Y. T. He and Wang proved the length-two case and derived the expansion used here. The case of shortest path length at least four remains open. [Wang](https://arxiv.org/abs/2405.01166) · [Chen, He and Wang](https://arxiv.org/abs/2410.07581)

In the notation of the proof, a composition $I$ is an ordered list of positive integers with sum $n$. Its basis element $e_I$ is the product of the elementary symmetric functions indexed by its parts. Reordering the parts preserves this product, so all terms in one group contribute to the same coefficient.

The proof groups orderings of the parts of each partition. Within each group, positive terms cover every negative term. A shorter argument works when two of the three paths have length three. The Lean file verifies nonnegativity of every coefficient in that shorter argument's explicit formula. The passage from the graph to the formula uses the published expansion. [Shorter proof](two-length-three-paths.md) · [Lean coefficient theorem](Positive.lean)

For the full length-three case, Lean verifies the rational weight inequality for groups of any size, the bound on the exceptional deficits, and the two inequalities for partitions containing a singleton. The paper gives the complete graph argument. [Lean group bounds](ThetaThreeBounds.lean)

Lean also verifies which orderings map to each group under prefix reversal, uniqueness of the inverse, and the separation of possible source positions for the singleton case. The identification with the graph's chromatic symmetric function and the assembly of these results into the final coefficient sum are given in the mathematical proof. [Lean prefix-reversal maps](ThetaThreeFibers.lean)

For arbitrary path lengths the proof appendix also gives exact coefficients for rectangular partitions $(r^m)$ and for $(r^m,1)$, including the residue classes where those coefficients vanish. [Coefficient formulas](proof.md#two-coefficient-formulas-for-arbitrary-path-lengths)

## Reproducing the computations

Both Python programs use the standard library.

- `python check_coefficients.py` computes the chromatic symmetric function directly from edge subsets for every theta graph on four through thirteen vertices and checks every coefficient against the composition formula.
- `python audit_c3.py 24` checks the grouping maps and two equivalent published expansions for all 81 eligible length-three graphs on up to 24 vertices.

The Lean file uses Lean 4.33.1 and mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Run `lake env lean Positive.lean` in a project with that mathlib revision.
