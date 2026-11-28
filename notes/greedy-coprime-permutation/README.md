# A greedy permutation defined by coprimality

Peter Master with OpenAI Codex, November 28, 2026.

Paolo Xausa and Michael De Vlieger's sequence starts with 1. Given the terms so far, choose the least unused positive integer $k$ for which the number of smaller terms coprime to $k$ exceeds the number of larger terms sharing a prime factor with $k$ by exactly one. Every positive integer occurs exactly once. [OEIS A400792](https://oeis.org/A400792)

An eligible choice always exists. For a prefix containing 1 and at least one other number, take a multiple of all its terms other than 1 that exceeds the prefix maximum. Its only coprime predecessor is 1. The prefix $[1]$ itself admits 2. Each choice is unused, so terms never repeat.

Suppose some $k>1$ never occurs. At every stage it has more smaller coprime predecessors than larger noncoprime ones. The difference starts positive. To fall from one to zero, the construction would have to pick a larger noncoprime term when $k$ itself was eligible. This contradicts the least-choice rule. There are fewer than $k$ smaller terms, so only finitely many larger terms sharing a factor with $k$ can ever appear.

The sequence has unbounded record values. Every record above 2 is even, since an odd record would already have the two smaller coprime predecessors 1 and 2 and no larger predecessor. Thus every missing even $k$ would have infinitely many larger noncoprime successors, a contradiction. Now all positive even numbers occur. For each $k>1$, the even multiples of $k$ again supply infinitely many such terms. This proves surjectivity.

[Lean proof](../../MathNotes/GreedyCoprime.lean) · [Formal statement](../../OMAStatements/S_oeis_a400792.lean)
