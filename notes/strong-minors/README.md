# Strong edge coloring in planar and minor-free multigraphs

A strong edge coloring requires different colors on two edge copies whenever their endpoints meet or are joined by an edge. Let P(D) and K(D) be the largest number of colors needed at maximum degree at most D, respectively among planar and K5-minor-free loopless multigraphs. For each positive integer D,

    P(D) ≤ K(D) ≤ P(D+3).

Thus the two classes have the same limiting upper ratio of colors to maximum degree. The finite 9D/2 conjecture for K5-minor-free multigraphs is still open. [Proof of the comparison](planar-comparison.md) · [Clique-sum coloring and exact multipartite palettes](torso-colorings.md) · [Original conjecture](https://doi.org/10.1002/jgt.22788).

An explicit nine-vertex planar family of maximum degree D requires exactly floor(9D/2)−5 colors for every D ≥ 5. At D = 10 it gives 40 pairwise conflicting edges, and at D = 20 it gives 85. [Construction and integer drawing](nine-vertices.md).

At maximum degree 10, **40 is the largest strong clique on at most ten vertices** among planar multigraphs. At maximum degree 20 the analogous maximum on at most nine vertices is 85. The upper bounds concern the number of pairwise conflicting edges. For the displayed witness, the strong chromatic index equals that number.

## Verification

The three Lean modules use Lean 4.33.1 with Mathlib. `Witness.lean` proves the exact ordinary strong chromatic index and maximum degree of the weighted support for every D ≥ 5. `StrongMinorTorso.lean` proves the local palette formula and octahedral bound. `StrongMinorRedirect.lean` proves the capacity orientation and the pullback of an ordinary coloring under redirection. The planar comparison uses a written graph decomposition proof.

```sh
lake env lean Witness.lean
lake env lean StrongMinorTorso.lean
lake env lean StrongMinorRedirect.lean
python verify_witness.py
```

For the upper bounds, every simple planar graph on at most n vertices can be padded with isolated vertices and extended to a triangulation on n vertices. Diagonal flips enumerate the triangulations up to isomorphism. There are 50 at order nine and 233 at order ten. In each triangulation the feasibility problem chooses the support, the edge types in the putative strong clique, and their multiplicities. It enforces a genuine connecting edge for each disjoint pair of selected types. Unselected connecting edges contribute one copy each to the vertex degrees. Any other multiplicity on an unselected edge can only consume more degree.

The following reproduces the two exhaustive infeasibility tests. The audited runs used NetworkX 3.7 and OR-Tools 9.15.6755. Increase the last argument, the per-graph time allowance in seconds, if any instance returns UNKNOWN. Successful output contains only INFEASIBLE, respectively 233 and 50 times.

```sh
python triangulations.py 9 10
python search.py 10 10 41 60
python search.py 9 20 86 60
```

The Lean proof of the witness and the Python check of its planar drawing are independent of the optimization solver. The upper bounds use exhaustive computation.
