# Matroid basis weights with three residue classes

Peter Master with OpenAI Codex, November 28, 2026.

The Schrijver–Seymour bound holds for every cyclic group of order $9q$ with $q$ prime and $q\ne3$. It also holds for every abelian group of order $12$ or $18$. The result allows arbitrary finite matroids and arbitrary nonempty sets of allowed weights at each element.

For a rank-$r$ matroid $M$, assign a set $W_e\subseteq G$ of allowed weights to each element. Put $S=\bigcup_B\sum_{e\in B}W_e$, taking the union over bases, and $H=\{h\in G:S+h=S\}$. For a coset $T$ of $H$, let $E_T=\{e:W_e\cap T\ne\varnothing\}$. The bound is

$$
|S|\ \ge\ |H|\left(1-r+\sum_{T\in G/H}r_M(E_T)\right).
$$

The [proof for cyclic groups of order $4q$](../) gives the saturation and contraction argument used below. It follows DeVos, Goddyn and Mohar. If every proper quotient of $G$ satisfies the bound, a counterexample of minimum size would be simple, of rank at least three, with $H=0$. Enlarge its weight sets while preserving $S$ until no further weight can be added. Each $W_e$ then has a nonzero stabilizer $H_e$, since an element with trivial local stabilizer would give the bound by contraction and Kneser's theorem. No nonzero group lies in all $H_e$. We rule out such a counterexample for the stated groups. [DeVos, Goddyn and Mohar, Theorems 1.3, 1.14 and 4.1](https://www.sfu.ca/~mohar/Reprints/2009/BM09_AM220_DeVos_KneserAdditionTh.pdf)

## The index-three case

Suppose $J$ has index three and is either cyclic of order $ps$ for distinct primes $p,s$, or elementary abelian of order $p^2$. Suppose every $H_e$ contains a prime-order subgroup of $J$. Any two distinct prime-order subgroups of $J$ generate $J$. There are at least two such subgroups among the elements, since a common period is impossible. By simplicity the corresponding elements lie in a common basis, or one element carries both subgroups and can itself be extended to a basis. Therefore $S$ contains a full coset of $J$.

Let $F\subset C_3=G/J$ be the set of full cosets. It has one or two elements. A basis whose weights can sum in a nonfull coset has a unique prime-order subgroup of $J$ among the periods of its elements. Call this subgroup its type. Two different subgroups would fill the entire coset. Replace each element $e$ by parallel copies $(e,g)$ for $g\in W_e$, with label $g+J$. A basis of copies specifies both an underlying basis and a choice of weights.

**Connectivity.** Bases of copies whose residue avoids $F$ are connected using steps that replace at most $|F|+1$ elements. To see this, start with two distinct avoiding bases $B,C$. Choose $c\in C\setminus B$ and exchange it into $B$ in place of an element outside $C$. The fundamental circuit allows such an exchange because $c$ is independent of $B\cap C$. Contract $(B\cap C)\cup\{c\}$ and restrict to the remaining elements of $B\cup C$. In this minor the exchanged basis is within $|F|$ exchanges of a basis avoiding the translated forbidden set. Indeed $C$ witnesses existence, and the proximity theorem with zero costs gives the claimed distance. After lifting, the new avoiding basis contains both $B\cap C$ and $c$. Iterate to increase overlap until reaching $C$. [Liu, Oki and Xu, Theorem 1](https://arxiv.org/html/2610.32798v1)

If $r>|F|+1$, successive bases in this chain share a copy and thus have the same type. It follows that the union of all nonfull contributions, together with the full cosets, is periodic. If there are no avoiding bases, the same conclusion follows because $S$ consists of full cosets. The remaining possibility is $r=3$ with exactly two full cosets. The last coset contains $d$ elements of $S$, where $0<d<|J|$. Some two bases contributing to it have different types $P,R$, or once again all of $S$ has a period.

## Two bases in the partial coset

Let $B,C$ be the two underlying bases, with specific weights chosen to give the partial residue. The bases are disjoint because their types differ. Every element of $C$ can replace at least two elements of $B$, since its fundamental circuit has length at least three in the simple matroid. Such a replacement cannot preserve the residue. The resulting basis would contain both types and fill the partial coset. The same holds with $B,C$ reversed.

Thus a residue repeated in the chosen triple on $B$ is absent from the triple on $C$, and conversely. Equal sums then force the triples to be either two permutations of $C_3$, or two constant triples of different values. For instance if the first is $(u,u,u+\delta)$ with $\delta\ne0$, the second uses only $u+\delta,u-\delta$. Their equal sums force two entries $u+\delta$ and one entry $u-\delta$, contrary to the repeated-residue condition. If the first is a permutation, the second has no repeated entries. If the first is constant, the second uses at most two residues and its sum is zero, forcing it to be constant. [Lean check of the residue cases](ThreeLayers.lean)

In the permutation case write $x_i\in B$ and $y_i\in C$ for the elements with residue $i$. Since $x_i,y_i$ cannot be exchanged in either direction, $y_i$ lies on the line through the other two $x$'s, and $x_i$ on the line through the other two $y$'s. In particular $x_0,y_1,y_2$ are collinear. The lines $x_0y_1$ and $x_0y_2$ also contain $x_2$ and $x_1$, respectively. This makes $B$ collinear, a contradiction.

Consequently $B$ has one common residue $u$ and $C$ a different common residue $v$. The partial residue is zero. Let $U,D$ be the elements admitting residues $u,v$, respectively. Every element in $U$ has type $P$ in the following precise sense: the prime-order subgroups of $J$ contained in its stabilizer consist exactly of $P$. Indeed any element outside $B$ admitting $u$ can be exchanged into $B$, using residue $u$ and keeping the sum zero. The other two elements retain type $P$. The same reasoning gives type $R$ on $D$. Thus $U,D$ are disjoint and each spans. An element $e$ admitting the third residue $t$ could be extended by an $x\in U$ independent of $e$, then by a $y\in D$ outside the closure of $\{e,x\}$. The resulting basis has residue $t+u+v=0$ and contains both types. This rules out every such $e$.

## Counting the ranks

Write $p=|P|$, $s=|R|$, so $|J|=ps$. Restrict to $M|U$, of rank three, and keep the weights of residue $u$. Translate that coset into $J$ by subtracting a fixed representative from each weight, then reduce modulo $P$. Before this translation the basis sums all lay in the partial coset. Each sum there comes with its full $P$-coset. Thus the quotient has at most $a=\lfloor d/p\rfloor<s$ attainable basis sums in the prime-order group $J/P$. Their stabilizer is trivial. The prime-order theorem bounds the sum of the ranks of its weight classes by $2+a$. Each quotient weight class consists of exactly the same set of elements for every one of its $p$ original colors, by $P$-invariance. The total rank sum over the original colors of residue $u$ is therefore at most $p(2+a)$. For $v$ the same estimate is $s(2+b)$, where $b=\lfloor d/s\rfloor<p$.

There are no other colors. Since $pa\le d$, $s(b+1)\le ps$ and $2p+s\le ps+2$ (equivalently $(p-1)(s-2)\ge0$),

$$
p(2+a)+s(2+b)\ \le\ 2+d+2ps.
$$

Subtracting two gives the required bound $1-r+\sum_g r_M(E_g)\le d+2ps=|S|$. This rules out the last case. [Lean check of the rank estimate](ThreeLayers.lean)

## Groups covered

In $C_{9q}$, take the index-three subgroup generated by the unique subgroups of orders $3$ and $q$. Every nonzero local stabilizer contains at least one of these. Every proper quotient is trivial, cyclic of prime-power order, or cyclic of order $3q$. The theorem of DeVos, Goddyn and Mohar covers these quotients.

For the noncyclic groups of orders $12$ and $18$, write $G=C_\ell^2\times C_m$ with $\{\ell,m\}=\{2,3\}$. Every proper quotient has order one, a prime, a prime square, or six, and is covered by the same theorem. The prime-order subgroups of $G$ are the lines of $C_\ell^2$ and the subgroup $Q$ of order $m$. Represent the lines by their actual lines in $\mathbb F_\ell^2$, and represent $Q$ by a line outside this plane in $\mathbb F_\ell^3$. A set of these lines spans three dimensions exactly when the subgroups generate $G$.

All the lines occurring in local stabilizers lie in one plane. Three independent lines on one element would give that element period $G$. If the lines of one element span a plane, an element with a line outside it would extend with the first to a basis with all of $G$ as its sumset. If every element has a single line and there are three independent directions, choose elements in these directions. They must lie on one rank-two matroid flat, since otherwise they extend to a basis whose sumset is $G$. Choose an element outside this flat. Its line must lie in the spans of each of the three pairs of directions, since every pair of the original elements makes an independent triple with the outside element. Those three pairwise spans have zero intersection. This is impossible. A common one-dimensional span would already give a global period.

If $Q$ occurs, the plane contains only one of the lines of $C_\ell^2$, and all local stabilizers contain that line or $Q$. These two subgroups generate a subgroup of index $\ell$. If $Q$ does not occur, every local stabilizer contains a line of $C_\ell^2$, which has index $m$. In both cases the subgroup in question is cyclic of order a product of distinct primes or elementary abelian of order a prime square. Its index is two or three. At index three the proof above applies. At index two the [parity exchange proof](../#the-index-two-subgroup) applies verbatim: a basis contains enough periods to fill a coset, and all bases in the remaining partial coset have the same type because consecutive bases in its parity layer share an element. This would give a period of $S$. The cyclic group of order twelve was proved in the same companion note. The cyclic group of order eighteen is the case $q=2$ above.
