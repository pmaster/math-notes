# Exactly when Siegl's bound is strict in height two

Let $P$ be an $n$-element poset with no chain of three elements. Write $B$ for its bipartite comparability graph and $\nu$ for the maximum size of a matching in $B$. For $0\le j\le \lfloor n/2\rfloor$, let $c_j$ be the coefficient of $e_{n-j}e_j$ in $X_{\mathrm{inc}(P)}$, with $e_0=1$. Let $s_j$ count standard strong $P$-tableaux of shape $(n-j,j)$, ignoring zero parts. At $n=0$ both numbers equal one.

**Theorem.** The strict inequality $c_j>s_j$ holds exactly when all three conditions below hold.

1. Some three vertices of $P$ induce $2+1$, a comparable pair and a third vertex incomparable to both.
2. $j<\nu$.
3. $n-2j\ge 3$.

Otherwise $c_j=s_j$. For partitions with three or more rows the coefficient and the tableau count both vanish.

### Reduction to the one-row gap

Write $G=\mathrm {inc}(P)$. Let $H(G)$ count vertex orders in which each successive pair is joined by an edge, and let $U(G)$ count acyclic orientations with exactly one sink, with no sink specified. Set $U(\varnothing)=H(\varnothing)=1$ for this formula. If $\mathcal M_j(B)$ denotes the set of unordered matchings with $j$ edges, then

$$
c_j-s_j=j!\sum_{M\in\mathcal M_j(B)}\big[U(G-V(M))-H(G-V(M))\big].
$$

For the coefficient identity, all colors occur at most twice. In degree $n$ the products $e_{n-k}e_k$, for $0\le k\le \lfloor n/2\rfloor$, form a basis of the span of the monomial symmetric functions $m_{(2^i,1^{n-2i})}$. The coefficient of this monomial basis element in $e_{n-k}e_k$ is $\binom{n-2i}{k-i}$ if $i\le k$, and zero otherwise. Thus the matrix is unitriangular. Introduce one more color of weight $z$. Extracting the coefficient of $z^2$ in $X_G(X+z)$ singles out a comparable pair, so it gives $\sum_{xy\in E(B)} X_{G-\{x,y\}}(X)$. On the elementary side a product with $k>0$ contributes $e_{n-k-1}e_{k-1}$. The $k=0$ term contributes zero. Comparing basis coefficients and iterating gives $c_j=j!\sum_M c_0(P-V(M))$. Stanley's sink theorem identifies the one-row coefficient $c_0$ with $U$ on every nonempty residual graph. [Stanley, Theorem 3.3](https://math.mit.edu/~rstan/pubs/pubfiles/100.pdf)

For the tableau identity, each double column is a comparable pair in its unique increasing order. The double columns give an ordered $j$-matching. Two adjacent double columns satisfy the incomparability-matching condition by matching entries in the same row. Their upper entries are distinct minima and their lower entries are distinct maxima. At the transition to a single column, its entry is incomparable to at least one member of the previous pair, since three distinct pairwise comparable vertices would form a three-element chain. The top of the previous pair is minimal, so there is no row descent at this transition. For two successive singleton columns the condition is precisely that their entries are incomparable. A filling is therefore strong exactly when the singleton suffix is a Hamilton path order of the residual incomparability graph. This proves $s_j=j!\sum_M H(G-V(M))$. The matching condition is Siegl's Corollary 3.8. [Siegl, p. 18](https://arxiv.org/pdf/2509.02841v3#page=18)

### The graph obstruction

For a nonempty finite graph $F$, orient its edges from later to earlier along a Hamilton path order. The resulting orientation has a unique sink and determines the whole vertex order, because the path totally orders the vertices by reachability. This gives $H(F)\le U(F)$.

If $F$ is disconnected, both counts are zero. If $F$ is complete, every acyclic orientation determines a total vertex order, so the counts agree. If $F$ is connected and noncomplete, take an induced path $x,z,y$ of length two, for instance the first three vertices on a shortest path between nonadjacent vertices. Begin an order with $z,x,y$ and append vertices one at a time adjacent to an earlier vertex. Orient edges from later to earlier. Every vertex except $z$ has an outgoing edge, so $z$ is the unique sink. Exchanging $x$ and $y$ gives the same orientation because they are nonadjacent. Hence it cannot come from a Hamilton path order. This proves $U(F)>H(F)$ exactly for connected noncomplete $F$.

Represent $P$ by two antichains $L,R$, with relations going from $L$ to $R$. Isolated elements may be placed on either side. The incomparability graph consists of two cliques, with a cross edge for each missing cell of the $L\times R$ comparability board. Thus for a residual poset its incomparability graph is connected and noncomplete exactly when its comparability board has both a filled and an empty cell. Such a board exists exactly when the residual poset contains an induced $2+1$. Indeed, between a filled cell and an empty cell one can move within a row and then within a column, so somewhere two cells sharing a coordinate have different values. Their three endpoints give the induced $2+1$. The converse follows by inspecting its comparable pair and third vertex.

It follows that the gap is positive exactly when deleting some $j$-matching leaves a mixed comparability board. This implies each of the three conditions of the theorem. In particular the surviving filled cell extends the deleted matching to size $j+1$.

### Keeping an obstruction after matching deletion

Assume the three conditions hold. Since $j<\nu$, there is a matching $M$ of size $j+1$. It covers $2j+2<n$ vertices. By symmetry, suppose $M$ leaves some row $x$ exposed. Choose an empty cell $(a,b)$. If $a$ is exposed, we already have an empty cell in a free row. Otherwise let $(a,t)$ be its matching edge. If $(x,t)$ is empty, use that empty cell and the exposed $x$. If $(x,t)$ is filled, replace $(a,t)$ by $(x,t)$. This preserves the size of the matching and leaves $a$ exposed. In all cases, some $(j+1)$-matching and some empty cell $(u,w)$ have $u$ exposed.

If $w$ is matched, retain its matching edge. If $w$ is exposed, retain any matching edge. Delete the other $j$ edges. The empty cell $(u,w)$ and the retained filled cell survive. This proves sufficiency and finishes the theorem.

### Relation to published work

The underlying lower bound in height two was already proved. Siegl's Corollary 3.10 gives containment of strong tableaux in powerful tableaux. Corollary 5.9 gives the powerful-tableau expansion for all 3-free posets. Applying the ordinary standard-word evaluation yields their elementary coefficients. This includes posets with an induced $2+2$. The refinement here is the equality and strictness classification. A targeted literature search found no statement of the three-condition cutoff. Priority has not been established. [Siegl, Corollaries 3.10 and 5.9](https://arxiv.org/pdf/2509.02841v3)

The verifier enumerates fixed colorings and every tableau filling independently. It checks column increase, row non-descent and each possible incomparability injection directly. It recovers elementary coefficients by triangular conversion of fixed-color monomial counts. The run covered every labeled board of dimensions $a\times(n-a)$ with $a\le n/2$ for $0\le n\le7$, plus 104 boundary or fixed-seed sampled boards on eight vertices. The resulting 6,206 boards included isolated vertices and empty boards. All 24,800 shape comparisons agreed with the criterion, including 15,136 strict inequalities. The two level sizes are in increasing order in this enumeration. The proof itself permits all level sizes and either orientation.

The Lean file `MatchingCutoff.lean` proves the equivalence between existence of a matching leaving a mixed board and the three stated conditions for arbitrary finite left and right vertex types. Its definition of matching number takes the greatest size admitting two injective endpoint lists that give actual board edges. The symmetric-function and orientation arguments above are mathematical proofs outside this Lean file.
