# The logarithmic asymptotic for partitions with colored ones

Peter Master with OpenAI Codex, November 28, 2026.

Let $a(n)$ count partitions of $n$ in which the ones can use any subset of $n$ distinct colors. Each color is available once. The other parts are uncolored. `Proof.lean` proves Václav Kotěšovec’s proposed logarithmic equivalent from that count. [OEIS A292507](https://oeis.org/A292507)

$$\log a(n)\sim n\log 2+\pi\sqrt{n/3}-\tfrac32\log n.$$

The lower bound comes from the largest binomial coefficient. The upper bound multiplies $2^n$ by an upper bound on the ordinary partition count. Both bounds have logarithm asymptotic to $n\log 2$. The written calculation in the companion note determines the smaller terms and their multiplicative constant. [Companion proof](https://github.com/pmaster/math-notes/tree/4413eac2efb84eb901df0058709188ce14c216b9/notes/partitions-with-colored-ones)

Check `Proof.lean` with Lean 4.33.1 and its matching mathlib using `lake env lean Proof.lean`. The last command prints the axioms of `ColoredPartitions.logarithmic_asymptotic`.

The ordinary-partition upper bound was formalized by Formally Correct. We ported two proofs to Lean 4.33.1. The source file carries the attribution and the Apache 2.0 license. [Original formalization](https://github.com/xiangyazi24/AnalyticCombinatorics/blob/7a1157d76b30c95d646f2e908762702859fb83b8/AnalyticCombinatorics/Ch8/Partitions/UpperBound.lean)
