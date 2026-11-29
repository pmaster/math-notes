# The first missing multiplicity for five squares is 448

Peter Master with OpenAI Codex, November 2026.

Let $R_k(n)$ count the nondecreasing $k$-tuples of nonnegative integers whose squares sum to $n$. Every multiplicity from 1 through 447 occurs among the values of $R_5$, and 448 never occurs. Robert Israel conjectured the omission in 2017 in Robert Price's sequence [A295159](https://oeis.org/A295159). The counts themselves form [A000174](https://oeis.org/A000174).

## A bound for all large integers

For odd $m>1$, Jacobi's four-square formula counts $8\sigma(m)$ signed, ordered representations of $m$. A nondecreasing nonnegative tuple accounts for at most $2^4 4!=384$ of them. Since 1 and $m$ are distinct divisors,

$$R_4(m)\;\geq\;\frac{\sigma(m)}{48}\;\geq\;\frac{m+1}{48}.$$

Israel also used this four-square estimate in a comment on [A295218](https://oeis.org/A295218).

Fix $n\geq7000$. Among the integers $0,1,\ldots,48$, at least 24 have parity opposite to $n$. For each such $x$, the integer $m=n-x^2$ is odd and at least $7000-48^2=4696$. The bound gives $R_4(m)\geq98$.

Append $x$ to each four-square representation and sort the five roots. From the resulting tuple and the value of $x$, deleting one copy of $x$ recovers the four-square representation. Each tuple therefore accounts for at most five pairs consisting of a chosen root $x$ and a four-square representation. It follows that

$$5R_5(n)\geq24\cdot98=2352,\qquad R_5(n)\geq471.$$

## Checking the finite interval

The accompanying [verifier](verify.py) computes $R_5(n)$ for every $0\leq n<7000$ in two ways. One computation enumerates nondecreasing five-tuples including zero. The other counts partitions into at most five positive squares and pads them with zeros. Its table starts with $D(0,0)=1$. For each positive square $s$, in increasing order, the update $D(j,t)\gets D(j,t)+D(j-1,t-s)$ runs through $j=1,\ldots,5$ in that order so that repeated squares are allowed. Summing over $j$ gives $R_5(t)$.

Both methods give the same 7000 counts. All values from 1 through 447 occur, 448 is absent, and 3057 is the largest argument with fewer than 449 representations. T. D. Noe's published [table for A000174](https://oeis.org/A000174/b000174.txt) provides an independent comparison. Together with the large-$n$ bound this proves the conjecture.

For related earlier results on five **positive** squares, see [Hagen von Eitzen's lower bound](https://math.stackexchange.com/questions/811824/what-is-the-largest-integer-with-only-one-representation-as-a-sum-of-five-nonzer) and [David A. Corneth's application to multiplicity two](https://oeis.org/A294736).
