# Two restricted cases of the directed Reed conjecture

Kawarabayashi and Picasarri-Arrieta’s proposed colouring bound holds for every orientation of a graph with 3-degenerate complement. It also holds for every semicomplete digraph whose digons form a bipartite graph. The general conjecture remains open.

Write $k=\vec\chi(D)$, $g=\max_v\sqrt{d^+(v)d^-(v)}$, and $w$ for the maximum order of a set of pairwise digon-adjacent vertices. A digon consists of the two opposite arcs between a pair of vertices. A pair is missing if neither arc is present. The target inequality is $k\le\lceil(g+1+w)/2\rceil$. The bound is Conjecture 1.6 in the November 2026 revision of the paper. For oriented graphs it specializes to the earlier conjecture of Harutyunyan and Mohar. [Kawarabayashi and Picasarri-Arrieta, Conjectures 1.3 and 1.6](https://arxiv.org/html/2407.05827v5)

## Common reductions

The empty digraph satisfies the inequality with zero colours. Suppose a nonempty digraph violates it. The ceiling gives $g\le 2k-3-w$, including equality. Take a smallest vertex set inducing a subdigraph $H$ of dichromatic number $k$. For every $v\in H$, any $(k-1)$-dicolouring of $H-v$ uses every colour on both its in-neighbourhood and its out-neighbourhood. Otherwise the missing colour can be assigned to $v$ without creating a monochromatic directed cycle. Hence both semidegrees in $H$ are at least $p=k-1$. Geometric degree decreases on taking subdigraphs.

If $Q=2k-3-w$, every vertex of $H$ has total degree at most

$$
B(k,w)=p+\left\lfloor\frac{Q^2}{p}\right\rfloor .
$$

Indeed $(d^+-p)(d^--p)\ge0$ implies $p(d^++d^-)\le d^+d^-+p^2\le Q^2+p^2$. We use the formula only when $p>0$ and $Q\ge0$. Each digon contributes two to total degree.

An oriented graph can be completed to a tournament on its vertex set. Any transitive set in the completion is acyclic in the original. Let $R_r$ be a sufficient order for a transitive subtournament on $r$ vertices. We use $R_4=8$, $R_5=14$, and $R_6=28$. For our purposes only the upper bounds are needed. Stearns' induction gives $R_r\le 2^{r-1}$. Reid and Parker prove the bound 14, and the bound 28 follows by considering the larger of one vertex's two neighbourhoods. See [Reid and Parker](https://doi.org/10.1016/S0021-9800(70)80061-8) and [Bellitto, Bousquet, Kabela and Pierron, Lemma 2.2 and Theorem 2.3](https://arxiv.org/html/2210.09936#S2).

## Theorem 1. Every orientation of a graph with 3-degenerate complement satisfies the conjecture

A graph is 3-degenerate if every nonempty induced subgraph has a vertex of degree at most three. The theorem includes tournaments and, more generally, all orientations obtained by deleting the edges of a forest, or of any 3-degenerate graph, from a complete graph.

In fact, in every violating oriented graph there would be a vertex-critical induced subdigraph $H$ of dichromatic number $k\ge4$ such that **each vertex is missing at least $k$ neighbours inside $H$**.

For $w=1$ the hypothetical upper bound is $g\le 2k-4$. The cases $k\le2$ are impossible, because a dichromatic graph with $k=2$ contains a directed cycle and therefore has $g\ge1$. If $k=3$, then $g\le2$, while the critical core has both semidegrees at least 2. They are exactly 2 everywhere. Picasarri-Arrieta proves $\vec\chi(H)\le\max(2,\max_v\min(d^+(v),d^-(v)))$ for every oriented graph, ruling this out. [Primary paper](https://arxiv.org/abs/2301.04881)

For $k=4$ the degree cap is 8. The minimum order of a 4-dichromatic tournament is 11, and at that order the unique one is the 5-in, 5-out regular Paley tournament. Every 11-vertex completion of a 4-dichromatic oriented graph must be this tournament, because no tournament of order 11 has dichromatic number greater than four. If a pair were missing, reversing its assigned arc in any one completion would give a second completion that is not regular. Consequently the only 11-vertex possibility is the whole Paley tournament, which violates the degree cap. There is also no 4-dicritical oriented graph on 12 vertices. This last statement applies to the vertex-critical $H$ because deleting arcs while keeping $\vec\chi=k$ until no more can be deleted gives a spanning subdigraph critical under all proper subdigraphs. It remains spanning because every vertex deletion from $H$ already lowers the dichromatic number. Thus $|H|\ge13$. [Neumann-Lara](https://doi.org/10.1016/0012-365X(93)E0113-I), [Bellitto et al., Theorem 1.2](https://arxiv.org/html/2210.09936#S1), [Aboulker et al., Proposition 8.4](https://arxiv.org/html/2207.01051#S8)

For $k=5$, Bellitto et al. prove that the least possible order is 19. They also note that no 23-vertex tournament needs six colours, since deleting a transitive 5-set leaves 18 vertices that admit four colours. Consequently $|H|\ge24$ for $k=6$. For all $k\ge6$, $|H|\ge 6k-12$. For the induction, if every tournament on at most $s-1$ vertices is $(j-1)$-dicolourable, where $s\ge24$, a tournament on $s+5\ge29$ vertices contains a transitive 6-set and the rest has order $s-1$. Every smaller tournament embeds in one of that order. Thus the minimum order for $j+1$ colours is at least $s+6$. [Bellitto et al., Theorem 1.2 and the case k=6](https://arxiv.org/html/2210.09936#S1)

| $k$ | Lower bound on $\lvert H\rvert$ | Maximum total degree $B(k,1)$ | Minimum missing neighbours per vertex |
|---|---:|---:|---:|
| 4 | 13 | 8 | 4 |
| 5 | 19 | 13 | 5 |
| $k\ge6$ | $6k-12$ | $5k-13$ | $k$ |

The last degree formula follows from $B(k,1)=5k-13+\lfloor4/(k-1)\rfloor$. In an oriented graph a vertex is missing $|H|-1-d^+-d^-$ neighbours. The table proves the obstruction. The complement on $V(H)$ therefore has minimum degree at least four, contradicting 3-degeneracy. This proves Theorem 1.

## Theorem 2. Every semicomplete digraph whose digons form a bipartite graph satisfies the conjecture

Semicomplete means that every distinct pair has at least one arc. If the induced critical core $H$ has no digon it is a tournament. Theorem 1 applies, and the target bound can only increase between $H$ and $D$. Otherwise $w(D)=2$ and $g\le 2k-5$. Writing $n=|H|$, the endpoint of a digon has total degree at least $n$, so $n\le B(k,2)$, with no extra unit.

Let $N_j$ denote the minimum order of a tournament requiring at least $j$ colours, with $N_0=0$. The oriented results cited above and the six-vertex threshold give the following lower bounds for $N_0,\dots,N_9$: $0,1,3,7,11,19,24,30,36,42$. Every bipartition $A,B$ of the graph of digons splits the digraph into two tournaments. If $H$ requires $k$ colours, the sum of their dichromatic numbers is at least $k$, so for some $i$ the first tournament needs at least $i$ and the second at least $k-i$. Thus $n\ge\min_{0\le i\le k}(N_i+N_{k-i})$. The finite minima yield the lower bounds in the table through $k=9$. [Neumann-Lara's six-vertex theorem, restated as Theorem 2.1](https://arxiv.org/html/2210.09936#S2)

At order $2R_r-1$, one part of any digon bipartition supplies a transitive $r$-set. From the bound of eight colours on 29 vertices, deleting such a 5-set at order 34 leaves 29 vertices, yielding nine colours. Repeat to obtain $n\ge5k-15$ for $k\ge9$. These bounds also cover all smaller orders, as any smaller semicomplete digraph in the class extends to the specified order by adjoining vertices with single arcs. The bipartition is used without assuming the parts have comparable sizes.

| $k$ | Lower bound on $n$ if $k$ colours are required | Upper bound $B(k,2)$ from a violating core |
|---|---:|---:|
| 4 | 6 | 6 |
| 5 | 10 | 10 |
| 6 | 14 | 14 |
| 7 | 18 | 19 |
| 8 | 22 | 24 |
| 9 | 30 | 29 |
| 10 | 35 | 34 |
| $k\ge11$ | $5k-15$ | $5k-17$ |

The degree cap is $B(k,2)=5k-17+\lfloor9/(k-1)\rfloor$. All rows from $k=9$ now give contradictions. For $k\le3$, the inequalities $k-1\le g\le2k-5$ are incompatible.

For the remaining cases, write $h$ for the maximum number of digons incident to a vertex of $H$. Since each vertex has total degree $n-1$ plus its number of incident digons, $h\le B(k,2)-n+1$. If $h\le2$, the graph of digons consists of paths, isolated vertices and even cycles. Its bipartition can then be chosen with sizes differing by at most one. Each component has bipartition sizes differing by at most one, and each imbalanced component can be flipped to place its larger side in the smaller current part. Every induced subdigraph inherits the same property.

- $k=4$. The only possible order is 6 and $h\le1$. Take a balanced bipartition with three vertices on each side. Some cross-pair is not a digon because $h<3$. Give this pair one colour. The two remaining vertices on each side form an acyclic pair. This uses three colours.
- $k=5$. The only possible order is 10 and $h\le1$. A balanced bipartition has two five-vertex tournaments, each 2-dicolourable.
- $k=6$. The only possible order is 14 and $h\le1$. One part of a digon bipartition has at least seven vertices, so contains a transitive triple. After deleting the triple, a balanced bipartition of the remaining 11 vertices has parts of orders 5 and 6, each 2-dicolourable. This uses five colours.
- $k=7$. The order is 18 or 19 and $h\le2$. A balanced bipartition gives two tournaments of order at most 10, each 3-dicolourable.
- $k=8$, $n=23$ or 24. Then $h\le2$. Some digon bipartition class has at least eight vertices and contains a transitive 4-set. The remainder has at most 20 vertices and splits equitably into two tournaments of order at most 10. This uses seven colours.
- $k=8$, $n=22$. Among the sums $N_i+N_{8-i}$, only $i=4$ can yield 22 or less, and both summands are at least 11. Thus each part of a digon bipartition has exactly 11 vertices. As $h\le3$, choose a cross-pair $x,y$ that is not a digon. Each part with its chosen vertex deleted has order 10 and can be coloured with three colours. Assign the pair $x,y$ the seventh colour.

This excludes every remaining value of $k$ and proves Theorem 2. In particular, disjoint digons are allowed, as are digon stars and complete bipartite graphs of digons.

**Independent degree form.** Let $b\ge3$. A semicomplete digraph $J$ with a bipartite graph of digons and at least one digon is $b$-dicolourable if every vertex satisfies

$$
b\bigl(d_J^+(v)+d_J^-(v)\bigr)\le b^2+(2b-3)^2.
$$

Indeed, put $k=b+1$ and suppose $\vec\chi(J)\ge k$. The displayed condition gives maximum total degree at most $B(k,2)$. Semicompleteness gives total degree equal to $|J|-1$ plus the number of incident digons at every vertex. A digon exists, so $|J|\le B(k,2)$. The full order table and its small-case constructions apply to $J$ itself. They require only that $\vec\chi(J)\ge k$, and their constructions give colourings with at most $k-1$ colours. No minimality assumption is needed.

The proofs use published extremal results, including published computer-assisted classifications. The finite order thresholds above are taken from those classifications. The table calculations can be checked by running `python verify_bounds.py` in this directory.
