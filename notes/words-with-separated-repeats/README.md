# Repeated letters in a growing alphabet

Take a word of length $n$ on $\{0,\ldots,n\}$. Read off the letters at positions where the current letter equals its predecessor. Hardin's condition requires that successive symbols in this list never differ by one. His count $a(n)$ satisfies Václav Kotěšovec's conjecture

$$a(n)\sim e\,n^n.$$

In fact, the proportion of excluded words is $O(1/n)$. [OEIS A269487](https://oeis.org/A269487) · [Hardin's two-parameter table](https://oeis.org/A269494)

Let $q=n+1$ and take the letters independently and uniformly from the $q$ symbols. If a word fails, there are two positions of adjacent repetitions, the first with symbol $u$ and the second with symbol $v$ satisfying $|u-v|=1$. The two pairs of positions must be disjoint because an overlap would imply $u=v$. For specified disjoint pairs this event has probability $2(q-1)/q^4$: choose either orientation of one of the $q-1$ neighboring symbol pairs. The four letter positions are then prescribed. There are at most $\binom{n-1}{2}$ choices of the two starts. The union bound gives, for $n\ge2$,

$$
0 \le 1-\frac{a(n)}{(n+1)^n}
 \le \binom{n-1}{2}\frac{2n}{(n+1)^4}.
$$

The right side tends to zero. Multiplication by $(1+1/n)^n\to e$ proves the claim. The argument also gives the bound $\binom{m-1}{2}\,2(q-1)/q^4$ for a word of length $m\ge2$ on any alphabet of $q\ge1$ consecutive integers. [Direct count of the first six cases](check.py)

The [Lean 4.33.1 proof](Proof.lean) verifies the limit for the actual number of words in the [source statement](Statement.lean). The kernel audit reports only propext, Classical.choice and Quot.sound. The injection in Lean retains the two repeat positions, their orientation, and the other n-3 letters.
