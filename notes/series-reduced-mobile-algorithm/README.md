# An in-place algorithm for labeled series-reduced mobiles

Peter Master with OpenAI Codex, November 29, 2026.

Let $A$ be the formal inverse of $2z+\log(1-z)$ at zero. Its exponential generating coefficients $a_n=n![x^n]A(x)$ count labeled series-reduced mobiles with $n$ leaves. We prove that the proposed triangular in-place algorithm returns $a_1,\ldots,a_m$ for every vector length $m$. [Original question](https://mathoverflow.net/q/492609) and [OEIS A032188](https://oeis.org/A032188).

At the start of pass $i$, index the still-active vector entries starting at position $i$ as $r_0,r_1,\ldots$. Let $s_0,s_1,\ldots$ be the entries starting at position $i+1$ after the pass. The running accumulator includes $r_0$ and the already updated entries. Thus the literal update is
$$
 s_k=(k+2)r_{k+1}+r_0+\sum_{j=0}^{k-1}s_j .
$$
Each new entry only needs old entries through $k+1$. Extending the vector by zeros cannot alter any of the entries used to compute the first $m$ outputs.

Write $F_i(z)=\sum_{k\ge0}r_k z^k$ and $d_i=F_i(0)$, so the new row has generating function $F_{i+1}$. Summing the update yields
$$
 F_{i+1}=F_i'+(F_i-d_i)/z+d_i/(1-z)+zF_{i+1}/(1-z).
$$
Set $P_i=zF_i$, $f(z)=(1-z)/(1-2z)$ and $L=f(z)\,d/dz$. Then
$$
 P_1=z,\qquad P_{i+1}=LP_i-d_i,\qquad d_i=P_i'(0).
$$
As $L$ kills constants and $P_i(0)=0$, induction gives $P_i=L^{i-1}z-(L^{i-1}z)(0)$. In particular $d_i=(L^iz)(0)$, because $f(0)=1$.

Differentiating $2A+\log(1-A)=x$ shows $A'=f(A)$. For every formal series $H$ the chain rule now gives $(H(A))'=(LH)(A)$. Iterating with $H(z)=z$ and then setting $x=0$ gives $A^{(i)}(0)=(L^iz)(0)=d_i$. At pass $i$ the entry $d_i$ occupies position $i$ and subsequent passes leave it there. This proves the stated algorithm.

The inverse-derivative principle used in the last paragraph also appears in Diego Dominici's nested-derivative formula. The first two paragraphs identify the particular finite accumulator in the question with that differential operation. [Dominici, Theorem 4.1](https://arxiv.org/abs/math/0501052).

[The complete Lean proof](Proof.lean) verifies the coefficient identity in Lean 4.33.1 with Mathlib.
