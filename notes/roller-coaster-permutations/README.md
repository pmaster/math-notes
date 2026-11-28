# Two questions on roller coaster permutations

Peter Master with OpenAI Codex, November 28, 2026.

Ahmed and Snevily conjectured which permutation comes first in lexicographic order among those maximizing the total number of runs after one deletion. We prove their formula and characterize every maximizer. We also show that the ratio of consecutive maxima over all subsequences tends to two, answering their growth question. [Ahmed and Snevily, *Some properties of Roller Coaster permutations*, Conjecture 3.1 and Question 7.1](https://tanbir.github.io/files/preprints/ahmed_snevily_roller_coaster_permutations.pdf)

For a word of distinct entries, a *turn* is an interior entry strictly larger or strictly smaller than both neighbors. A word of length at least three has one more monotone run than it has turns. All positions and sums below use the conventions of the original paper.

## Deleting one entry

For a permutation $w$ of $[n]$, $n\ge4$, write $S(w)$ for the sum of the numbers of runs in its $n$ one-entry deletions. Then

$$
\max_w S(w)=(n-1)(n-2)+2.
$$

Equality holds exactly for the alternating permutations satisfying both endpoint conditions: the first entry lies strictly between the second and third entries, and the last lies strictly between the two preceding entries.

To prove this, call an interior entry that is not a turn a defect. A word of length $n-1$ has $n-2$ runs minus its number of defects. We therefore minimize $D(w)=n(n-2)-S(w)$, the sum of the defects in the deletions. A defect on an original consecutive triple survives each of the $n-3$ deletions outside it. Consequently a nonalternating permutation has $D(w)\ge n-3$.

If $w$ alternates, all the defects come from triples made consecutive by deleting the second or third entry of a consecutive quadruple. For a quadruple $(a,b,c,d)$ starting with a descent, those two possible defects are indicated by $a>c$ and $b>d$, respectively, with the first comparison coming from $(a,c,d)$ and the second from $(a,b,d)$. For a quadruple starting with an ascent, the two inequalities reverse.

Each comparison between $w_i$ and $w_{i+2}$, for $2\le i\le n-3$, occurs in two quadruples. They start in opposite directions, so the comparison contributes exactly one defect. This accounts for $n-4$. The two comparisons at the ends occur only once. At the left a defect occurs precisely when $w_1$ lies outside the interval with endpoints $w_2,w_3$. The analogous condition at the right follows by reversal. The minimum is therefore at least $n-4$, and equality has the characterization above as soon as one such permutation exists.

For even $n$ take $(2,1,4,3,\ldots,n,n-1)$. For odd $n$ use the same adjacent reversed pairs on the first $n-3$ numbers, then append $(n,n-2,n-1)$. These permutations attain the bound. They are also the lexicographically first maximizers. The left endpoint condition excludes a first entry of 1. The prefix $(2,1)$ is feasible and hence first. After any complete prefix of reversed pairs, the next entry is a peak and is followed by a smaller unused entry. The smallest possible choice of the pair is therefore the two smallest remaining values in decreasing order. The displayed constructions realize every such choice up to the final pair or triple. In an odd final triple the first peak must exceed the last peak by the right endpoint condition, and the middle entry is lower than both. This forces the stated triple. This proves Conjecture 3.1 and its accompanying Claim 3.1.

## Successive maxima over all subsequences

Let $T_n$ denote the maximum, over permutations of $[n]$, of the sum of the runs of every subsequence of length at least three. For every $n\ge3$,

$$
2\ \le\ \frac{T_{n+1}}{T_n}\ \le\ 2+\frac{16}{n-2}.
$$

Give shorter words score zero. Append an entry to a permutation and pair every old subsequence with its extension by the last entry. Appending never lowers its score. For a word of length at least three it adds at most one run. A word of length two can gain at most two runs upon reaching length three. Thus

$$
2T_n\le T_{n+1}\le 2T_n+2^{n+1}.
$$

For the lower bound extend an optimal permutation. For the upper bound delete the last entry of an optimal permutation and standardize its prefix. The bound on the increase applies to its $2^n$ subsequences. Now take any alternating permutation of $[n]$. Each of its $n-2$ consecutive triples is retained by exactly $2^{n-3}$ subsequences. It contributes a turn at a different middle position from every other retained original triple. Hence $T_n\ge(n-2)2^{n-3}$. The ratio bound follows, and its limit is 2. This answers Question 7.1.

One also obtains a linear asymptotic with bounded error after dividing by $2^n$. Let $A_n$ be the greatest expected number of turns when each position of a permutation is retained independently with probability $1/2$. In concatenating two retained words every existing interior turn survives. Only their two adjacent endpoints can acquire new turns. Restricting an optimal permutation to its two blocks gives the upper bound below, and concatenating optimal blocks on disjoint value sets gives the lower bound:

$$
A_m+A_n\le A_{m+n}\le A_m+A_n+2.
$$

By the superadditive lemma, $A_n/n$ has a limit $\alpha$; it is bounded because there are at most $n$ retained entries. Applying both inequalities to $k$ blocks of length $n$ and letting $k$ tend to infinity gives $A_n\le\alpha n\le A_n+2$ for each $n$. The expected score is $A_n+\Pr(\operatorname{Bin}(n,1/2)\ge3)$, so $T_n=2^n(\alpha n+O(1))$. Under a uniform random permutation, each interior entry of a retained word is a turn with probability $2/3$, conditional on the retained positions. This gives $\alpha\ge1/3$, while the expected number of retained entries gives $\alpha\le1/2$. Determining the exact constant is a separate question.

The all-subsequence problem of counting maximizers in each size remains open. Botler and Netto use weighted triples to study its finite optima. [Botler and Netto, *New Bounds on Roller Coaster Permutations*](https://doi.org/10.5753/etc.2021.16378)

The [exhaustive check](verify.py) tests the deletion formula, the equality criteria and the lexicographically first maximizer on every permutation of lengths four through nine.

## Formal proof of Question 7.1

The Lean theorem `RollerCoaster.permutationMaximum_ratio_tendsto_two` proves the limit for the maximum over permutations of the integers from 0 through $n-1$. It defines the runs and the subsequence score and proves that replacing distinct entries by their ranks preserves the score. The file was checked with Lean 4.33.1. [Lean proof](Ratio.lean) · [Axiom report](axioms.txt)

The inversion graph of every maximizing permutation of length at least five is connected. At length four, $2143$ is the unique exception. [Proof of the sharp connectivity threshold](Connectedness.md)

[Exact counts at lengths 30 through 33](finite-counts/) give four maximizers at each even length and 1,024 at each odd length in this range.
