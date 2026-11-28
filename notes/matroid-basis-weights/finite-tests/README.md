# Finite tests for the Schrijver–Seymour basis-weight conjecture

Peter Master with OpenAI Codex, November 28, 2026.

Let $M$ be a finite matroid of rank $r$, labeled by an abelian group $G$. Write $E_i$ for its nonempty label classes and $S$ for its set of basis sums. Passing to $G/\operatorname{stab}(S)$ reduces the stabilizer conjecture to
$$
 |S|\ge 1+D,\qquad D=\sum_i r(E_i)-r,\qquad \operatorname{stab}(S)=0.
$$
Indeed the quotient image is aperiodic, has cardinality $|S|/|\operatorname{stab}(S)|$, and its label classes are precisely the cosets in the original statement. All ranks below are finite. Two finite decision procedures follow. The unrestricted conjecture remains open.

## A counterexample with k sums has a small minor

**Proposition.** If the aperiodic inequality fails with $k=|S|$, the same labeled matroid has a minor with $k$ attainable sums, translated by a fixed group element, and still violating the aperiodic inequality. The minor has rank and corank both at most $k(k+1)/2$. Its ground set has at most $k(k+1)$ elements.

Fix a basis $B$. Given a nonempty family of bases including $B$, delete the complement of their union and contract their common intersection. The bases of this minor lift exactly to bases of the original matroid between the intersection and the union. Their sums upon lifting are translated by the weight of the intersection. Enlarging the family enlarges the set of lifted sums.

Begin with $B$ alone. If the current minor gives $j<k$ lifted sums, put those $j$ sums in a forbidden set. With every cost zero, the proximity theorem of Liu, Oki and Xu gives a basis avoiding the forbidden set at exchange distance at most $j$ from $B$. Adjoin that basis. The number of lifted sums increases strictly, so the distances of all the adjoined bases sum to at most $1+2+\cdots+(k-1)$. This proves that all $k$ sums already survive.

The failure of the inequality gives $D\ge k$. For each label class choose an integer
$$
 0\le d_i\le r(E_i)-|B\cap E_i|,\qquad \sum_i d_i=k.
$$
For every positive $d_i$, adjoin one more basis containing $d_i$ more elements of $E_i$ than $B$ does. It can be obtained by $d_i$ exchanges, each taking a new element of $E_i$ and removing an element outside $E_i$. To see the next exchange, choose a class element outside the closure of the class elements in the current basis. Its fundamental circuit contains a basis element outside the class. Iterate until the desired gain is achieved.

Let $B'$ be $B$ after contraction of the common intersection. In the final minor, the new class rank exceeds or equals $|B'\cap E_i|+d_i$, since the witness and $B$ lose exactly the same elements under contraction. Consequently the new excess is at least $\sum_i d_i=k$. Every original sum survives and there are no additional lifted sums. Finally the rank of the final minor counts elements of $B$ absent from at least one chosen basis; its corank counts elements outside $B$ occurring in at least one. Both are bounded by the sum of the exchange distances from $B$, at most $k(k-1)/2+k$.

It follows directly that the conjecture is decidable for each fixed finite group. The proposition also gives a finite decision procedure over **all** abelian groups for any fixed number of attainable sums $k$. Enumerate matroids on at most $k(k+1)$ elements, partitions into label classes, and the finite group-relation types described below.

## A fixed number of label classes and arbitrary groups

**Proposition.** For every fixed $t$ there is an algorithm deciding whether the conjecture holds for all finite matroids over all abelian groups with at most $t$ nonloop label classes modulo the stabilizer.

Work in the aperiodic quotient and use at most $t$ labels. For their classes define the integral polymatroid
$$
 f(A)=r_M\left(\bigcup_{i\in A} E_i\right),\quad A\subseteq [t].
$$
Its integral base profiles are exactly
$$
 V_f=\{x\in\mathbb Z_{\ge0}^t:x([t])=f([t]),\ x(A)\le f(A)\text{ for every }A\}.
$$
The forward inclusion follows from independence. For the reverse inclusion, take $x_i$ copies of class $E_i$ in Rado’s independent-transversal theorem. Its rank condition reduces exactly to the displayed inequalities. Conversely every such integral polymatroid has a matroid realization: give class $i$ a disjoint set of $f(\{i\})$ clones and call a subset independent when its counts obey all the rank inequalities. Heredity is immediate. If an independent set cannot be augmented by any element of a larger independent set, for every class with more elements in the latter there is a saturated inequality involving that class. Saturated sets of classes are closed under union by submodularity. Their union contains all classes with a gain and is already saturated for the smaller set, contradicting independence of the larger set. The expanded matroid realizes $f$, since a greedy profile in any order with $A$ first attains $f(A)$.

Normalized, nonnegative, increasing submodular set functions on $[t]$ form a pointed rational polyhedral cone in $2^t-1$ coordinates. The integer points have a finite effectively computable Hilbert basis $\mathcal H_t$ by Gordan’s lemma and Hilbert-basis algorithms. The usual integer decomposition theorem for polymatroid bases gives
$$
 V_{f_1+f_2}=V_{f_1}+V_{f_2}.
$$
For a direct proof, expand the two summands on a common ground set containing $f_1(\{i\})+f_2(\{i\})$ clones of class $i$. Given $x\in V_{f_1+f_2}$, select a set $X$ with profile $x$. For every $Y\subseteq X$ with counts $y$, the rank of $Y$ in expansion $j$ is $\min_{A\subseteq[t]}(f_j(A)+y([t]\setminus A))$ by the greedy polymatroid rank formula (or Rado). For any $A,B\subseteq[t]$,
$$
 y(A)+y(B)-y([t])\le y(A\cap B)\le f_1(A\cap B)+f_2(A\cap B)\le f_1(A)+f_2(B).
$$
Thus $|Y|\le r_1(Y)+r_2(Y)$. Edmonds’s matroid partition theorem splits $X$ into two independent sets, and their cardinalities sum to the two full ranks, so both are bases. This gives the reverse inclusion. The forward inclusion is immediate.

Consequently the basis sums for $f=\sum_j f_j$ form the exact sumset of the summands’ basis sums. Each summand is aperiodic when the total is, because any period of one summand is a period of the total. Kneser’s addition theorem gives $|S_f|\ge 1+\sum_j(|S_{f_j}|-1)$, and the singleton rank excess $D$ is additive. Thus it suffices to check the finitely many elements of $\mathcal H_t$. Conversely these atoms themselves are matroid realizable, so failure at any atom gives an actual counterexample.

## Testing one finite profile over every abelian group

Fix a nonempty finite profile set $V\subseteq\mathbb Z^t$, a point $v_0\in V$, and distinguish the nonempty label classes. All label assignments are homomorphisms $\phi:\mathbb Z^t\to G$. Form a finite set of relation vectors containing

* $e_i-e_j$ for pairs of nonempty classes,
* $v-w$ for all $v,w\in V$,
* $v-v_0+w-w'$ for all $v,w,w'\in V$.

The relations in the kernel decide whether different classes have different labels and give the exact image cardinality. They also decide aperiodicity. Any period belongs to $\phi(V)-\phi(v_0)$; for a candidate $\phi(v-v_0)$, test whether for every $w\in V$ there is $w'\in V$ with $\phi(v-v_0+w-w')=0$. The image is finite, so inclusion under a translate implies equality.

Enumerate all subsets $R$ of the finite test vectors, form $U_R=\mathbb Z^t/\langle R\rangle$, and use Smith normal form to discard any case in which a test vector outside $R$ is also zero. Each retained case is realized by the quotient map into $U_R$. Conversely every realization gives a consistent case, since every relation generated by true test equations must itself hold. If a finite ambient group is required, preserve the torsion of $U_R$ and reduce its free coordinates modulo an integer larger than every absolute free coordinate in the finite nonzero tests. This preserves each test.

## Sources and scope

[Schrijver and Seymour, *Spanning trees of different weights*](https://ir.cwi.nl/pub/1609/1609D.pdf). [Liu, Oki and Xu, *Proximity Theorem and FPT Algorithm for Minimum Group-labeled Matroid Bases*, Theorem 1](https://arxiv.org/html/2610.32798v1). [DeVos, Goddyn and Mohar, *A generalization of Kneser’s addition theorem*](https://doi.org/10.1016/j.aim.2008.11.003). [Ferudun, *The Schrijver–Seymour Bound for Four Weight Classes*, October 17, 2026](https://doi.org/10.5281/zenodo.23427507).

An October 11 note already gives a finite-group model preserving the image, periods and class ranks for *each given input*. The two propositions here give finite tests for whole families with fixed $k$ or $t$. [Earlier finite-group reduction, Section 2](https://github.com/AlecKriebel/Math/blob/b61d2266e26735c3152415b37eb468baf46cc7d3/unsolved_math_prioritization/attempts/3064/PROOF.md)

Ferudun explicitly uses the class-rank polymatroid, its integral sumset decomposition, and Kneser. These are also the starting points of the second proposition. His four-class result verifies ten atom types by hand; the propositions here use a general Hilbert basis and a finite enumeration of all possible group relations. Decidability for five classes does not establish that the five-class bound is true. A [separate note](../) proves the inequality for all cyclic groups of order $4q$ with $q$ an odd prime.
