# Counting powers of two in integer partitions

Peter Master with OpenAI Codex, November 28, 2026.

Let $a(n)$ count all occurrences of $2,4,8,\ldots$ in all ordinary partitions of $n$, with multiplicity. Václav Kotěšovec conjectured the following two asymptotics in 2016. Write $p(n)$ for the ordinary partition function. [OEIS A073119](https://oeis.org/A073119)

$$
a(n)\sim\frac{\sqrt{6n}}{\pi}p(n)
     \sim\frac{\exp(\pi\sqrt{2n/3})}{2\pi\sqrt{2n}}.
$$

The proof uses the binary digit sum to estimate the error in replacing $a(n)$ by a partial sum of partition numbers.

### An exact convolution

Write $p(0)=1$. For $1\le d\le n$, count a partition with $m$ copies of $d$ once for each $k=1,\ldots,m$. Partitions with at least $k$ copies correspond to all partitions of $n-kd$ by removing those copies. Summing first over $d=2^j$ for $j\ge1$, then grouping by $r=kd$, gives

$$
a(n)=\sum_{r=1}^{n}\nu_2(r)\,p(n-r).
$$

Here $\nu_2(r)$ is the number of positive powers of two dividing $r$. If $s_2(m)$ denotes the number of ones in the binary expansion of $m$, then

$$
\sum_{r=1}^{m}(\nu_2(r)-1)
=\sum_{j\ge1}\left\lfloor\frac{m}{2^j}\right\rfloor-m
=-s_2(m).
$$

The last equality follows by summing the contribution of each binary digit. For $m\le n$ the absolute value is at most $1+\lfloor\log_2 n\rfloor$. The weights $p(n-r)$ are nonincreasing in $r$, since adding a part of size one injects the partitions of $k$ into those of $k+1$. Summation by parts now gives, for $n\ge1$,

$$
0\le\sum_{k=0}^{n-1}p(k)-a(n)
\le (1+\lfloor\log_2 n\rfloor)p(n-1).
$$

Indeed, with $w_r=p(n-r)$, the difference equals $s_2(n)w_n+\sum_{r=1}^{n-1}s_2(r)(w_r-w_{r+1})$.

### Evaluating the partial sum

Put $c=\pi\sqrt{2/3}$ and $H(x)=e^{c\sqrt x}/(4\sqrt3\,x)$ for $x>0$. The Hardy–Ramanujan formula gives $p(n)\sim H(n)$. [Hardy and Ramanujan, *Asymptotic formulæ in combinatory analysis* (1918)](https://doi.org/10.1112/plms/s2-17.1.75)

Define $G(x)=2\sqrt{x}\,H(x)/c$. Its derivative is $H(x)(1-1/(c\sqrt{x}))$. On $[n,n+1]$ the ratio $H(x)/H(n)$ tends uniformly to one, since $\sqrt{n+1}-\sqrt n\to0$ and $(n+1)/n\to1$. Hence $G(n+1)-G(n)\sim H(n)\sim p(n)$. The increments of $G$ are eventually positive and $G(n)\to\infty$. Summing the increment ratio bounds from any sufficiently large fixed index yields

$$
\sum_{k=0}^{n-1}p(k)\sim G(n)\sim\frac{2\sqrt n}{c}p(n).
$$

The digit-sum error divided by $\sqrt n\,p(n)$ tends to zero. This proves the two stated asymptotics, including their constants.
