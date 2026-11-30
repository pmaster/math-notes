# Random saturation for overlapping cliques

Fix an edge probability strictly between zero and one. For every clique size $r\ge4$, with probability tending to one as $n$ grows, $G(n,p)$ contains a maximal subgraph avoiding $F_r$ with at most $C(p,r)n$ edges. The forbidden graph $F_r$ consists of two $r$-cliques sharing $r-1$ vertices, a new vertex adjacent to both tips, and one further vertex forming a triangle with the new vertex and the first tip.

[The proof](proof.md) gives the random construction and its probability estimates. A degree argument gives the matching linear order of growth. The general Diskin–Hoshen–Zhukovskii conjecture remains open. [Original paper](https://arxiv.org/abs/2303.12046)

The script uses Python's standard library. Run `python verify_48.py` and compare its output to [verification.json](verification.json). It checks two finite constructions for the seven-vertex member of the family. In the 54-vertex example every missing edge creates a copy of the forbidden graph.

[Construction.lean](Construction.lean) verifies that the starting graph avoids the forbidden pattern and that adding the marked edge to either local configuration creates a copy. It uses Lean 4.33.1 and Mathlib. The estimates for the random graph are proved in the paper.

The second checker, [verify_batches.py](verify_batches.py), embeds three unequal batches and five remaining vertices for $r=4,5,6$. For all three 221-vertex examples it verifies an explicit injection of the forbidden graph for every missing edge outside the five-vertex remainder. [Outputs](batch-checks.json)
