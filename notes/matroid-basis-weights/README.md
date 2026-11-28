# Basis weights in the cyclic groups of order $4q$

Peter Master with OpenAI Codex, November 28, 2026.

Let $q$ be an odd prime, $G=\mathbb Z/(4q)$, and $M$ a finite matroid of rank $r$. For a labeling $w:E(M)\to G$ put $S=\{\sum_{e\in B}w(e):B\text{ a basis}\}$ and $H=\operatorname{stab}(S)$. Then
$$
 |S|\ \ge\ |H|\left(1-r+\sum_{C\in G/H}r_M(w^{-1}(C))\right).
$$
The argument extends the contraction proof of DeVos, Goddyn and Mohar. The additional step is a connectivity argument for bases of prescribed parity. The unrestricted conjecture remains open.

## Parity-preserving basis exchanges

Let the elements of a matroid carry labels in $\mathbb F_2$. Any two bases with the same label sum can be joined through bases with that sum by steps that replace at most two elements. Moreover the overlap with the target can be made to increase at every step.

Let $B,C$ be distinct bases of the same parity. Work in the minor that contracts $B\cap C$ and restricts to $B\cup C$. The parts of $B,C$ remaining there are disjoint bases. An exchange that brings an element of $C$ into $B$ increases their overlap. If $B$ contains fewer label-one elements than $C$, some label-one element of $C$ lies outside the closure of the label-one elements of $B$. Its fundamental circuit allows the removal of a label-zero element. This is an overlap-increasing exchange that increases the label-one count. If $B$ has more ones, use the same argument for label zero. Recompute the minor after each exchange.

If the two counts differ, their difference is at least two, so two exchanges towards the target count restore parity and increase overlap. If the counts agree, take any overlap-increasing exchange. If it changes the count, the counts now differ by one, and the preceding argument supplies a second exchange restoring the target count. Repetition terminates at $C$.

## Reduction to periodic sets of allowed labels

Use the set-valued version in which every element $e$ carries a nonempty set $W(e)\subseteq G$. Write
$$
 S=W(M)=\bigcup_{B\text{ basis}}\ \sum_{e\in B}W(e),\qquad E_C=\{e:W(e)\cap C\ne\varnothing\}.
$$
The same inequality holds with $E_C$ in place of $w^{-1}(C)$. Every proper quotient of $G$ is cyclic of prime-power order or of order $2q$, or is trivial. The set-valued bound for these groups is Theorem 4.1 of DeVos, Goddyn and Mohar, their set-valued restatement of Theorem 1.14. Thus any counterexample with $H\ne0$ is excluded by passing to the quotient by $H$. Suppose now $H=0$ and take a counterexample minimizing $r+|E|$.

Delete loops. Merge parallel elements by taking the union of their allowed label sets. The basis image and the ranks $r(E_C)$ are unchanged. Ranks zero and one satisfy the assertion directly. After the simplification, a rank-two matroid is uniform. The set-valued inequality for uniform matroids is the sequence-of-sets addition theorem of DeVos, Goddyn and Mohar (Theorem 1.3): for sets $W_1,\ldots,W_n$ and $r$ distinct positions, it gives the same bound with $r(E_C)=\min\{r,|\{i:W_i\cap C\ne\varnothing\}|\}$. Therefore assume $M$ is simple and $r\ge3$.

Enlarge all $W(e)$ subject to preserving $S$, until no single element can be added to any $W(e)$. Enlargements cannot diminish the rank sum on the right, so the enlarged data are still a counterexample. Write $E_g=E_{\{g\}}$. We have
$$
 W(e)=\{g:e\in\operatorname{cl}_M(E_g)\}.
$$
One inclusion follows from $e\in E_g$ whenever $g\in W(e)$. For the other, if $E_g$ spans $e$ then in any basis using $e$ with the newly offered label $g$, some element of $E_g$ outside the closure of $B-e$ can replace $e$. Thus this label produces no new sum and maximality includes it.

For every $e$, let $A_e=W(e)+W(M/e)$ and $H_e=\operatorname{stab}(A_e)$. This is the set of sums from bases containing $e$. Maximality implies $H_e=\operatorname{stab}(W(e))$. Indeed adjoining $W(e)+H_e$ adds no new sum to $A_e$, and a period of $W(e)$ is automatically a period of $A_e$.

If $H_e=0$, both summand sets in $A_e$ are aperiodic. Kneser’s theorem, the inductive bound on $M/e$, and the closure identity give
$$
 \begin{aligned}
 |S|&\ge |W(e)|+|W(M/e)|-1\\
 &\ge |W(e)|+1-(r-1)+\sum_g r_{M/e}(E_g\setminus\{e\})-1\\
 &=1-r+\sum_g r_M(E_g).
 \end{aligned}
$$
In the final line, $r_{M/e}(E_g\setminus\{e\})=r_M(E_g)-1$ exactly when $E_g$ spans $e$ and otherwise equals $r_M(E_g)$. This contradicts failure. Every $H_e$ is therefore nonzero.

## The index-two subgroup

Let $P,Q$ be the subgroups of orders $2,q$ respectively. The cyclic group $G$ has exactly these two minimal nonzero subgroups. Each $H_e$ therefore contains $P$ or $Q$. If all contain the same one, it is a period of every basis sumset and hence of $S$, contradicting aperiodicity. There consequently exist distinct elements $e,f$ with $P\le H_e$ and $Q\le H_f$. By simplicity a basis contains both. Its sumset is periodic under $J=P+Q$, hence contains a full coset of $J$.

There are only two cosets of $J$. The other coset $C$ must have a nonempty proper intersection with $S$, since otherwise $J$ is a period of $S$. Put a parallel copy $(e,g)$ of $e$ into a new matroid for each $g\in W(e)$, labeling the copy by $g$. Its bases are exactly bases of $M$ with one allowed label chosen per element. Reduction modulo $J$ labels the copies by $\mathbb F_2$.

Consider a copy-basis whose sum belongs to $C$. All its original elements have $H_e$ containing $P$ and not $Q$, or all have $H_e$ containing $Q$ and not $P$. Otherwise their stabilizers generate $J$, so the sumset of this one underlying basis would contain all of $C$. Call these the two types. By the parity-exchange lemma, all copy-bases with sum in $C$ are connected by steps changing at most two copies. Since $r\ge3$, consecutive bases have at least one copy in common. They consequently have the same type, and there is one type throughout $C$.

If that common type is $P$, take a sum from $C$ and alter one of its chosen element labels by any member of $P$. The new choice is allowed and stays in $C$. This proves $S\cap C$ is $P$-periodic. The other coset is full, so $P$ is a period of $S$. For the other type the same argument gives period $Q$. Both conclusions contradict $H=0$, proving the bound.

The [index-three argument](three-residues/) proves the bound for cyclic groups of order $9q$ with $q$ prime and $q\ne 3$, and for every abelian group of order 12 or 18.

## Earlier results

DeVos, Goddyn and Mohar prove the bound for cyclic groups of prime-power order and for groups whose order is a product of two primes. Hamidoune and da Silva assume that every nonzero difference of element labels generates the cyclic group. Ferudun allows any abelian group when the labels occupy at most four stabilizer cosets. The theorem above allows arbitrary labels and any number of classes in the cyclic groups of order $4q$.

A [separate note](finite-tests/) gives finite tests for counterexamples with a fixed number of attainable weights or a fixed number of label classes.

## Sources

[Schrijver and Seymour, *Spanning trees of different weights*, 1990](https://ir.cwi.nl/pub/1609/1609D.pdf). [DeVos, Goddyn and Mohar, *A generalization of Kneser's addition theorem*, Theorems 1.3, 1.14 and 4.1](https://www.sfu.ca/~mohar/Reprints/2009/BM09_AM220_DeVos_KneserAdditionTh.pdf). [Journal publication](https://doi.org/10.1016/j.aim.2008.11.003). [2006 CMS account of the earlier group cases](https://www2.cms.math.ca/Events/CMS-SMM-2006/abs/gt.html). [Hamidoune and da Silva, *Distinct matroid base weights and additive theory*](https://arxiv.org/abs/0903.0642). [Ferudun, *The Schrijver-Seymour bound for four weight classes*](https://eulersolve.org/papers/opg-369/). [Liu, Oki and Xu, 2026, discussion after Conjecture 3](https://arxiv.org/html/2610.32798v1).
