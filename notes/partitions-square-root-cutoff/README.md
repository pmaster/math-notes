# The lower envelope for partitions with parts at most the square root

Peter Master with OpenAI Codex, November 28, 2026.

Let $a(n)$ count the partitions of $n$ whose largest part is at most $\sqrt n$. In 2024 Václav Kotěšovec gave the leading constant on square arguments and conjectured the decimal value of the lower envelope. Both arise from the fractional part $\{\sqrt n\}$. [OEIS A097356](https://oeis.org/A097356)

Let $v$ be the positive solution of $v^2=\int_0^v s/(e^s-1)\,ds$. Set

$$
b=1-e^{-v},\qquad d=e^{2v}/b,\qquad C=\frac{v}{2\pi\sqrt{2-3e^{-v}}}.
$$

Then the full oscillation is

$$
\frac{n\,a(n)}{d^{\sqrt n}}=C\,b^{\{\sqrt n\}}+o(1).
$$

In particular the limit superior is $C=0.1582087202672504\ldots$ and the limit inferior is $Cb=0.0881548837986971165\ldots$. These are asymptotic envelopes. For example $a(2)=1$ while $(Cb)d^{\sqrt2}/2$ is approximately $1.00948$.

### Derivation

Write $P(n,k)$ for the number of partitions with largest part at most $k$. For $u=k/\sqrt n$, the uniform Szekeres formula, in Canfield's form, gives

$$
P(n,k)=\frac{f(u)}n e^{\sqrt n\,g(u)}(1+o(1))
$$

uniformly near $u=1$. Put $w=w(u)>0$ where $w^2/u^2=I(w)$ and $I(w)=\int_0^w s/(e^s-1)\,ds$. In this notation

$$
g(u)=2w/u-u\log(1-e^{-w}),\qquad
f(u)=\frac{w}{2\pi u\sqrt{2-(2+u^2)e^{-w}}}.
$$

The uniform version uses the actual integer cutoff $k$ in $u=k/\sqrt n$. [Canfield, *From recursions to asymptotics* (1997)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v4i2r6/pdf/) · [Romik, *Partitions of n into t√n parts*, Theorem 1 and Section 2](https://doi.org/10.1016/j.ejc.2004.02.005)

The integrand in $I$ is positive and decreasing, so $wI'(w)\le I(w)$ and $w/\sqrt{I(w)}$ is strictly increasing with positive derivative. Its limits at zero and infinity are zero and infinity. Thus $w(u)$ is smooth near one and $w(1)=v$. Differentiating the implicit equation gives

$$
\left(\frac2u-\frac{u}{e^w-1}\right)w'=\frac{2w}{u^2}.
$$

Substitution in the derivative of $g$ leaves $g'(u)=-\log(1-e^{-w})$. Now set $\theta=\{\sqrt n\}$ and $k=\lfloor\sqrt n\rfloor$, so that $u=1-\theta/\sqrt n$. Uniformly for $0\le\theta<1$,

$$
\sqrt n\,g(u)=\sqrt n\,g(1)+\theta\log b+O(n^{-1/2}),\qquad f(u)=C+o(1).
$$

This proves the displayed oscillation. At $n=m^2$ the fractional part is zero, while at $n=(m+1)^2-1$ it tends to one. Since $0<b<1$, these subsequences attain the two limiting envelopes.
