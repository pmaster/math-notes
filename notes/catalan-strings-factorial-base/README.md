# A recurrence for Catalan strings in falling factorial base

Peter Master with OpenAI Codex, November 28, 2026.

Let $a_n$ count strings $d_0,\ldots,d_{n-1}$ of nonnegative integers with $d_0=0$, $d_{i+1}\le d_i+1$ and $d_i\le n-i$. Include the empty string, so $a_0=1$. Gionata Neri conjectured the following recurrence for Joerg Arndt's sequence in 2018. [A206464](https://oeis.org/A206464)

$$
a_n=\sum_{k=0}^{\lfloor n/4\rfloor}(-1)^k
\binom{\lfloor n/2\rfloor+1-k}{k+1}a_{n-1-k}\qquad(n\ge1).
$$

Let $B(i,l)$ count the ways to append $i$ more digits after a digit $l$. The first appended digit is at most $i$ and at most $l+1$. This gives Alois P. Heinz's recurrence from the sequence entry,

$$
B(0,l)=1,\qquad B(i+1,l)=\sum_{j=0}^{\min(i+1,l+1)}B(i,j),
\qquad B(i,0)=a_{i+1}.
$$

Two consequences explain the alternating coefficients. For $l\ge2$ and $l\le i+1$, subtraction of adjacent partial sums gives

$$
B(i,l)=B(i+1,l-1)-B(i+1,l-2).
$$

Also $B(i,1)=a_{i+2}-a_{i+1}$. Induction on $l$, using Pascal's identity, now gives for $0\le l\le i+1$

$$
B(i,l)=\sum_{j=0}^{\lfloor(l+1)/2\rfloor}(-1)^j
\binom{l+1-j}{j}a_{i+l+1-j}.
$$

Indeed the contributions to the coefficient indexed by $j$ come from index $j$ at $l-1$ and index $j-1$ at $l-2$. Their unsigned coefficients are $\binom{l-j}{j}$ and $\binom{l-j}{j-1}$, with missing terms understood as zero.

For $n\ge2$, set $l=\lfloor n/2\rfloor$ and $i=n-l-1$. Here $i$ is either $l-1$ or $l$. The two counts $B(i,l)$ and $B(i,l-1)$ agree because both allow every possible next digit; this holds also when $i=0$. Subtract their two expansions. With $j$ marking the term $a_{n-j}$, the binomials combine once more by Pascal's identity:

$$
0=\sum_{j=0}^{\lfloor(l+2)/2\rfloor}(-1)^j
\binom{l+2-j}{j} a_{n-j}.
$$

The first term is $a_n$. Moving the other terms to the right and writing $k=j-1$ gives Neri's formula. For $n=1$ it says $a_1=a_0=1$.

The array of completion counts also occurs in Gascuel, Hendy, Jean-Marie and McLachlan's work on tandem duplication trees. A206464 is its leftmost column after shifting indices. Yang and Zhang used a related binomial elimination for the *row sums*, counted in A086521 and A264868. Here the equal entries at the saturated end of each row yield the recurrence for the leftmost column. [Array and index conventions](https://oeis.org/A264869) · [Gascuel et al.](https://doi.org/10.1080/10635150390132821) · [Yang and Zhang](https://doi.org/10.1093/molbev/msh115)

`check.py` checks the recurrence from the original digit constraints by direct enumeration through length ten, then compares it against Heinz's completion counts through length 150.
