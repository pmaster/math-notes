# Mathar's recurrence for antidiagonal sums of pattern-avoiding words

Let $w(k,l)$ count the length-$l$ words on an alphabet of size $k$ avoiding the subsequence patterns 112 and 221. Put $a_n=\sum_{k+l=n+1}w(k,l)$ with $k,l\ge1$. We prove the recurrence R. J. Mathar proposed for $a_n$ in 2013. [OEIS A093963](https://oeis.org/A093963)

Write $(k)_d=k(k-1)\cdots(k-d+1)$. A word with distinct letters contributes $(k)_l$ choices. Otherwise let $d<l$ be the length of its longest initial segment of distinct letters. Choose the segment in $(k)_d$ ways and choose the repeated letter in $d$ ways. Every subsequent letter must equal it, since two copies followed by a different letter form one of the two forbidden patterns. Conversely every word formed this way avoids the patterns. This is the fixed-alphabet enumeration of Burstein and Mansour, Theorem 9. [Original paper](https://arxiv.org/pdf/math/0110056) · [OEIS A093966](https://oeis.org/A093966)

Let $F(t)=\sum_{d\ge0}d!t^d$ and $t=x^2/(1-x)$. All series are formal. Since $\sum_{k\ge d}(k)_d x^k=d!x^d/(1-x)^{d+1}$, summing the distinct words and the words with a repeat separately gives

$$
A(x)=\sum_{n\ge1}a_nx^n
=\frac{F(t)-1}{x(1-x)}+\frac{tF'(t)}{(1-x)^2}.
$$

The first term uses $l=d$. For the second term, summing $x^{l-1}$ over $l\ge d+1$ gives $x^d/(1-x)$. Comparing the coefficients of $t^d$ yields $t^2F'(t)=(1-t)F(t)-1$. Consequently,

$$
A(x)=\frac{(1-2x^2)F(t)+x^2-1}{x^2(1-x)^2}.
$$

Set

$$
\begin{aligned}
P(x)&=2-5x-4x^2+18x^3-9x^4-8x^5+6x^6,\\
Q(x)&=-x^2+2x^3+x^4-4x^5+2x^6.
\end{aligned}
$$

Differentiate the expression for $A$, using $dF(t)/dx=t'((1-t)F(t)-1)/t^2$. Multiplying out gives

$$
P(x)A(x)+Q(x)xA'(x)=2x+x^2-4x^3+2x^4.
$$

For $n\ge7$, the right side has zero coefficient at $x^n$. In the left side, $x^jxA'(x)$ contributes $(n-j)a_{n-j}$. Thus

$$
\begin{aligned}
0={}&2a_n-5a_{n-1}-(n+2)a_{n-2}+2(n+6)a_{n-3}\\
&+(n-13)a_{n-4}-4(n-3)a_{n-5}+2(n-3)a_{n-6},
\end{aligned}
$$

as conjectured. The accompanying verifier checks the differential identity symbolically and tests the recurrence independently against the finite word-count formula. [Verifier](verify.py)

### A finite-sum proof for Lean

The Lean proof uses $K(n,d)=d!\binom{n-d}{d}$ for $0\le d\le n$, and the two sums $G_n=\sum_d K(n,d)$ and $H_n=\sum_d dK(n,d)$. Pascal's identity gives $G_{n+2}=G_{n+1}+G_n+H_n$. The binomial identity

$$
(n-d)K(n-1,d)=(n-2d)K(n,d)
$$

gives, on summing, $R_n=2G_{n+2}-3G_{n+1}-(n+1)G_n+(n+1)G_{n-1}=0$ for $n\ge1$. Terms outside their support are zero. In the antidiagonal word count, the change in the all-distinct terms is $G_{n+1}-G_n$, and the change from a first repeat is $H_n$. Hence $a_n-a_{n-1}=G_{n+2}-2G_n$. Substituting this into Mathar's left side yields $R_n-4R_{n-2}+4R_{n-4}=0$.

The Lean file proves the exact catalogue statement from the finite word-count definition. [Lean proof](proof.lean) · [Statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a093963.lean)
