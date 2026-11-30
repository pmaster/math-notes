# When is Siegl’s strong-tableau bound strict?

Siegl conjectured that, for a finite (3+1)-free poset, the number of strong tableaux of each shape is at most the corresponding elementary coefficient of its chromatic symmetric function. The conjecture holds for every poset of height at most two by results in Siegl’s paper. Here we determine exactly when that inequality is strict in height two, and check the conjecture for every (3+1)-free poset on at most ten elements. [Siegl, *Toward Lower Bounds for Chromatic Symmetric Functions in the Elementary Basis*](https://arxiv.org/pdf/2509.02841v3)

Suppose the poset has height at most two, has $n$ elements, and its comparability graph has maximum matching size $\nu$. At shape $(n-j,j)$ the bound is strict exactly when the poset contains an induced comparable pair together with a third element incomparable to both, $j<\nu$, and at least three elements remain after deleting $j$ disjoint pairs. The bound is an equality in all other cases. The proof expresses the difference as a sum over matchings. [Proof](height-two-strictness.md)

## Finite verification

The census checked all 56,460 isomorphism classes on zero through ten elements. It found 288,273 strict inequalities and no violations among 2,176,733 choices of poset and shape. At order ten alone there are 43,109 eligible posets. The published checks for natural unit interval orders cover a subclass. The conjecture remains open at larger orders. [Counts and input hashes](census-results.json)

The input is Brendan McKay’s catalogue of nonisomorphic Hasse diagrams. The census takes the transitive closure and checks the incomparable elements at each vertex for a three-element chain. The surviving class counts agree at each order with the published enumeration. [Input files](https://users.cecs.anu.edu.au/~bdm/data/digraphs.html) · [Guay-Paquet, Morales and Rowland](https://arxiv.org/abs/1303.3652)

For each surviving poset, the program enumerates its partitions into chains. These count colorings with specified color multiplicities once repeated block sizes are accounted for. It computes each elementary coefficient by back-substitution in the monomial expansion of products of elementary functions. This matrix is unitriangular when its rows are ordered by decreasing partitions and its columns by their transposes. Each tableau is counted by choosing its columns in order and checking the row inequalities and the required injections between neighboring columns.

If the poset has height $h$, every color class has size at most $h$. A product of at most $h$ elementary functions also has individual variable degrees at most $h$. The same triangular change of basis spans that subspace. Thus a shape with more than $h$ rows has both coefficient and strong count zero. We evaluated 967,239 comparisons directly. This vanishing argument accounts for the other 1,209,494.

## Reproducing the checks

Use Python 3.12 or later. Download the desired Hasse file from McKay’s catalogue. Keep the catalogue filename. For example, run the order-ten census with

```sh
python census.py hasse10.txt.gz --workers 3
```

The census uses Python’s standard library. The two independent sample checks also use NumPy. Run `python check_samples.py` for weighted proper-coloring evaluations and literal tableau fillings. Run `python verify_cutoff.py` to check the height-two strictness criterion directly on 6,206 bipartite boards.

The accompanying Lean file proves the sharp matching cutoff over arbitrary finite bipartite boards. It compiles with Lean 4.33.1 and Mathlib. The coefficient and tableau interpretation of that matching statement is proved in the mathematical note. The full census runs in Python. [MatchingCutoff.lean](MatchingCutoff.lean)
