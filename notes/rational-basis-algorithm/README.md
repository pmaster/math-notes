# Extracting the coefficients of A208832 in place

Peter Master with OpenAI Codex, November 29, 2026.

Paul D. Hanna defined $a_n$ by
$$
\frac1{1-x}=\sum_{n\ge0} a_n x^n\prod_{i=1}^n\frac{1-ix}{1+ix}.
$$
The proposed in-place algorithm computes these coefficients for every vector length. [Original question](https://mathoverflow.net/q/482170) and [OEIS A208832](https://oeis.org/A208832).

**Proof.** Let $r_q$ be the entry at zero-based position $q$ before pass $i$, and let $s_q$ be the output of that pass. Initially $r_q=1$. When the inner loop reaches $q$, its running value $u_q$ is $r_q$ if $q=0$, and otherwise already includes the update from the preceding position. The two updates in the question say precisely
$$
 u_0=r_0,\quad u_{q+1}=r_{q+1}+i u_q,\quad s_q=r_{q+1}+2i u_q.
$$
Consequently $u_q=\sum_{j=0}^q i^{q-j} r_j$. This proves the author's second description in terms of $R(i,q)$, where $s_q=R(i,q)$ and $r_q=R(i-1,q)$. Every output at position $q$ reads only input positions through $q+1$, so a length-$m$ vector gives all the rows needed for its first $m$ recorded outputs.

Put $F_i(x)=\sum_{q\ge0}R(i,q)x^q$ and $d_i=F_i(0)$. Summing the displayed updates coefficientwise gives
$$
 F_i=\frac{F_{i-1}-d_{i-1}}x+\frac{2i}{1-ix}F_{i-1}.
$$
Writing $w_i=(1-ix)/(1+ix)$ gives $F_{i-1}=w_i(d_{i-1}+xF_i)$. Substitute this identity successively in $1+xF_0$. The result is
$$
 1+xF_0
 =1+\sum_{n\ge1}d_{n-1}x^n\prod_{i=1}^n w_i.
$$
After $N$ substitutions the remaining term is divisible by $x^{N+1}$, which justifies this identity in formal power series. Since $F_0=1/(1-x)$, the left side is $1/(1-x)$. Each basis series $x^n\prod_{i=1}^n w_i$ has leading term $x^n$, so coefficients in this basis are unique. Thus $d_{n-1}=a_n$ for every $n\ge1$. The initially recorded value is $d_0=1$, as in the finite program.

[The complete Lean proof](Proof.lean) verifies the coefficient identity in Lean 4.33.1 with Mathlib.
