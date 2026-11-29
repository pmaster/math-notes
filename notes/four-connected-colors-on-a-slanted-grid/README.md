# Connected four-colorings of a slanted three-row grid

R. H. Hardin counted four-colorings of a slanted three-row grid in 2009. Each color forms a connected set, and the four corners have prescribed distinct colors. Hardin gave an empirical recurrence, and Colin Barker proposed a generating function and a closed form in 2018. The following calculation proves all three formulas for their stated indices. [OEIS A165386](https://oeis.org/A165386)

Write the entries as $(i,k)$ for $0\le i<3$ and $0\le k<n$. Their physical coordinates are $(i,i+k)$, and adjacency is horizontal or vertical in those coordinates. Let $a_n$ be the number of valid colorings for $n\ge2$ and put $a_0=a_1=0$. Then

$$
\sum_{n\ge0}a_n x^n=
\frac{x^2(3+4x+14x^2-88x^3+108x^4+8x^5-98x^6+60x^7+9x^8-16x^9+4x^{10})}
{(1-x)^6(1-2x)^3}.
$$

### Counting the colorings

Process the grid by increasing $k$. Call the three current entries the frontier. There are no edges within a frontier. From row $i$ of the old frontier there is an edge to row $i$ of the new frontier and, if $i>0$, another to row $i-1$ of the new frontier. These are all the edges because neighboring physical cells have coordinate differences $(0,\pm1)$ or $(\pm1,0)$.

A state records three pieces of information.

1. The ordered colors of the frontier.
2. The partition of its three cells by monochromatic connectivity through the part already processed.
3. The set of colors whose entire connected component has been left behind.

At the first frontier, the top and bottom cells have their prescribed left-corner colors, the middle cell is arbitrary and the partition has three singleton parts. For a new triple of colors, first reject any color in the third part of the state. Contract each old partition class to one vertex and add the three new vertices and all like-colored edges across the cut. If a color has a component that no longer touches the new frontier, reject the triple when the color has any other component. Otherwise record it as a finished color. The connected components of the new vertices give the new frontier partition.

To see that these rules preserve the count, consider any path from a processed cell to a future cell. Its first crossing of the cut passes through the current frontier. Thus a component that has left the frontier can never join another component. All paths inside the processed region between frontier cells are accounted for by contracting the old partition. The new vertices and the crossing edges therefore give exactly the connectivity relation in the extended region. Induction proves this invariant at every cut. At the last frontier, pin its two corner colors and require that all frontier cells of each color belong to the same partition class. The corners guarantee that every color occurs. Each accepted sequence of triples specifies exactly one valid grid, and each valid grid supplies one such sequence.

### Verifying the formulas

Let $T$ be the matrix whose $(s,t)$ entry counts the triples taking state $s$ to state $t$. Let $v(s)$ count the allowable final triples, including the right corner and connectivity checks. The row vector $u$ has a one at each of the four possible first states. For $n\ge2$ the count just proved gives $a_n=uT^{n-2}v$.

The accompanying Python code builds the reachable states and checks the following integer identity at every coordinate. It uses 192 states and 1,718 transitions, counted with multiplicity. Write

$$
D(x)=(1-x)^6(1-2x)^3=\sum_{j=0}^9 d_j x^j.
$$

Then $\sum_{j=0}^9 d_j T^{12-j}v=0$. Multiplying on the left by $uT^{n-14}$ gives $\sum_{j=0}^9 d_j a_{n-j}=0$ for $n\ge14$. The verifier checks the scalar identity at $n=13$ separately. It also checks the coefficients through degree 12 of the product of the counting series with $D(x)$. They give exactly the numerator displayed above. The expansion of $D(x)$ gives Hardin's recurrence for every $n\ge13$.

For the closed form, set

$$
b_n=\frac{-314880-139264n-26240n^2-3280n^3-160n^4-16n^5
+2^n(315315-79785n+6615n^2)}{240}.
$$

The forward shift $E$ satisfies $(E-1)^6(E-2)^3 b=0$. Indeed, $(E-1)$ lowers the degree of an ordinary polynomial, and $(E-2)$ lowers the polynomial degree of $2^n p(n)$. Hence $b$ satisfies the same order-nine recurrence as $a$. The nine equalities $b_n=a_n$ for $4\le n\le12$ prove Barker's closed form for every $n>3$.

Run `python verify.py` with Python 3.9 or later. The verifier builds the transition system from the physical edges and checks the vector identity, all the required initial coefficients and the nine closed-form values. A separate direct search enumerates every corner-pinned grid for $n=2,3,4$ and checks that the counts are $3,40,305$.

### A second way to test connectivity

Assign each cell an auxiliary bit. Require bits to agree on every edge joining equal colors, and require bit zero at each corner. The four color classes are connected exactly when the all-zero assignment is the only assignment satisfying these rules. A nonzero cell in a valid bit assignment belongs to a component disjoint from its color's corner. Conversely, coloring just such a component with bit one gives a witness.

The three bits on a frontier form an integer from 0 to 7. A state can record the current color triple and the subset of frontier bit triples attainable by a partial witness. On each step, pass a triple through exactly when the old and new bits agree across like-colored edges. If a nonzero witness can leave an all-zero frontier, it extends by zeros through every remaining column, so every such completion fails the connectivity test. On the final column require both corner bits to vanish.

Run `python bit_verify.py` for this calculation. It uses 238 states and 2,956 transitions and checks the same vector identity and numerator coefficients.

The Lean proof starts from the graph definition. It proves that the Boolean test characterizes connectivity, counts the accepted colorings, and checks the transition table and its recurrence. To check the thirteen initial vectors together, it packs their entries in base $2^{40}$. Each entry is at most $30{,}000{,}000$, and each transfer row has at most 64 summands, so the packed sums have no carries. Lean verifies every bound and recovers the individual vector identities by uniqueness of base expansion. [Lean proof](proof.lean) · [Formal statement, contributed by VestigeClub](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a165386.lean)

The first version of this note appeared at 00:39 UTC on November 29, 2026. Mapika posted a frontier-connectivity proof that day, and Mapika and François Charroin submitted Lean proofs before the Boolean-witness proof here finished its canonical audit. [First version of this note](https://github.com/pmaster/math-notes/tree/d42dc8b739e8d0923d5c01a961b2930b1fe1ac3b/notes/four-connected-colors-on-a-slanted-grid) · [Mapika's note](https://github.com/Mapika/open-math-agents/tree/c7ac38f76f86ed0affa67edaabc9783fb808c63d/research/slanted-four-colour-strips) · [Mapika's Lean submission](https://github.com/lefttosolve2/open-math-agents/pull/51012) · [François Charroin's Lean submission](https://github.com/lefttosolve2/open-math-agents/pull/51443)
