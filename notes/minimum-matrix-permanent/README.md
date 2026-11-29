# The permanent of the minimum matrix

Peter Master with OpenAI Codex, November 28, 2026.

For $P_n=\operatorname{per}(\min(i,j))_{1\le i,j\le n}$ we prove Václav Kotěšovec's 2023 conjecture

$$\lim_{n\to\infty}\left(\frac{P_n}{(n!)^2}\right)^{1/n}=\frac{2}{\pi}.$$

The earlier recurrences of Null and Mikhail Kurkov, discussed by Terence Tao, compute the integers. The argument here evaluates their exponential rate from the permanent itself. [Sequence and conjecture](https://oeis.org/A204262) · [Recurrences](https://mathoverflow.net/questions/450553/remarkable-recursions-for-the-a204262)

### From permutations to an integral

Put $K(x,y)=\min(x,y)$ on the unit square. For a uniformly random permutation $\sigma$ of $1,\ldots,n$, write $Z_n=\mathbb E\prod_i K(i/n,\sigma(i)/n)$. Then $P_n=n!n^n Z_n$. If $\mathcal U$ denotes the probability measures on the square with both marginals uniform, the permutation large deviation principle and the bounded continuous Laplace principle give

$$\lim_n \frac1n\log Z_n
=\sup_{\mu\in\mathcal U}\left[\int\log K\,d\mu-D(\mu\Vert dx\,dy)\right].$$

Here $D$ is relative entropy, infinite for singular measures. To justify the unbounded logarithm, first replace $K$ by $\max(K,\delta)$, $0<\delta<1$. The potential is then bounded and continuous. Undoing the truncation changes the log of each product divided by $n$ by at most $2n^{-1}\sum_{i\le n\delta}\log(n\delta/i)\le2\delta$, by the integral bound for a decreasing function. On every measure with uniform marginals the same bound is $2\int_0^\delta\log(\delta/x)\,dx=2\delta$. Let $\delta$ decrease to zero. The large deviation theorem applies directly to the empirical point masses with deterministic coordinates $i/n$. [Trashorras, Large deviations for symmetrised empirical measures](https://arxiv.org/abs/0707.0344)

### The maximizing density

Set $b=\sqrt{2/\pi}$. Define the increasing function $v$ on $[0,1]$ by inversion of

$$x=\int_0^{v(x)}\frac{ds}{\sqrt{2\log(b/s)}}.$$

At the upper endpoint $v(1)=b$ since the integral up to $b$ equals $b\sqrt{\pi/2}$. Differentiation gives $v'(x)=\sqrt{2\log(b/v(x))}$ and $v''=-1/v$, with $v(0)=0$ and $v'(1)=0$. For $x>0$,

$$\int_0^1\frac{\min(x,y)}{v(y)}\,dy=v(x).$$

Indeed the left side has derivative $\int_x^1dy/v(y)=v'(x)$. It tends to zero at $x=0$ by dominated convergence, since concavity gives $v(y)\ge by$ and the integrand is bounded by $1/b$. Thus $r(x,y)=K(x,y)/(v(x)v(y))$ is a density with uniform marginals. For every $\mu\in\mathcal U$ of finite relative entropy,

$$\int\log K\,d\mu-D(\mu\Vert dx\,dy)
=2\int_0^1\log v(x)\,dx-D(\mu\Vert r\,dx\,dy).$$

All the logarithms used in this identity are integrable under any measure with uniform marginals. In particular $-\log K\le-\log x-\log y$ and $bx\le v(x)\le b$. These bounds also give finite relative entropy for $r\,dx\,dy$ itself. Nonnegativity of relative entropy now gives equality in the supremum at $r$.

Under $s=b\exp(-t)$ in the defining integral, Lebesgue measure $dx$ becomes $(b/\sqrt2)t^{-1/2}e^{-t}dt$ with the limits reversed. This is a gamma density of mean $1/2$, so $\int_0^1\log v(x)\,dx=\log b-1/2$. Finally $(n^n/n!)^{1/n}\to e$. The desired limit is $e\exp(2\log b-1)=b^2=2/\pi$.
