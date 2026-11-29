# Partitions with a different color for each available one

Peter Master with OpenAI Codex, November 28, 2026.

In A292507 a partition of $n$ can use any subset of $n$ colored ones, each color at most once. All larger parts are uncolored. We prove a multiplicative equivalent that determines the constant beyond the three terms of Václav Kotěšovec's 2019 logarithmic conjecture. [OEIS A292507](https://oeis.org/A292507)

$$
a(n)\sim \frac{\pi}{6}e^{\pi^2/24}\,
             \frac{2^n e^{\pi\sqrt{n/3}}}{n^{3/2}}.
$$

Put $\alpha=\pi/\sqrt6$. Let $p(k)$ count ordinary partitions and $q(k)$ count those without ones, with $q(0)=1$. Removing a single one gives $q(k)=p(k)-p(k-1)$ for $k\ge1$. Choosing the colors in a partition gives the binomial transform

$$
a(n)=\sum_{k=0}^n {n\choose k}q(k)=2^n\,\mathbb E[q(K)],
\qquad K\sim\operatorname{Bin}(n,1/2).
$$

### Partitions without ones

Increasing a largest part by one gives an injection from partitions without ones of $k$ to those of $k+1$ for $k\ge2$. Thus $q$ is eventually nondecreasing. Take $h=\lfloor\varepsilon\sqrt k\rfloor$ with fixed $\varepsilon>0$. Telescoping gives

$$
\frac{p(k)-p(k-h)}h\le q(k)\le\frac{p(k+h)-p(k)}h.
$$

The Hardy–Ramanujan equivalent is $p(k)\sim e^{2\alpha\sqrt k}/(4\sqrt3\,k)$. Divide the bounds by $p(k)/\sqrt k$ and take the limit inferior and superior. The outer limits are $(1-e^{-\alpha\varepsilon})/\varepsilon$ and $(e^{\alpha\varepsilon}-1)/\varepsilon$. Letting $\varepsilon\downarrow0$ proves

$$
q(k)\sim Q(k),\qquad Q(x)=\frac{\alpha}{4\sqrt3}\,x^{-3/2}e^{2\alpha\sqrt x}.
$$

[Hardy and Ramanujan (1918)](https://doi.org/10.1112/plms/s2-17.1.75)

### Averaging over the choice of colors

Set $\mu=n/2$ and $\lambda=\alpha/\sqrt\mu$. Uniformly for $|k-\mu|\le n^{3/5}$, Taylor expansion of the square root and the power factor gives

$$
q(k)/Q(\mu)=(1+o(1))e^{\lambda(k-\mu)}.
$$

The quadratic remainder in the exponent is $O(n^{6/5-3/2})=o(1)$. For all $k\ge\mu/2$, concavity of the square root gives the upper bound $q(k)/Q(\mu)\le C e^{\lambda(k-\mu)}$ with an absolute constant. For $k<\mu/2$, eventual monotonicity bounds this ratio by $(1+q(\lfloor\mu/2\rfloor))/Q(\mu)=o(1)$.

The exponential weight has total expectation

$$
\mathbb E\,e^{\lambda(K-\mu)}=\cosh(\lambda/2)^n\longrightarrow e^{\alpha^2/4}.
$$

Dividing the weighted binomial law by this expectation gives the binomial law with success probability $e^\lambda/(1+e^\lambda)$. Its mean differs from $\mu$ by $O(\sqrt n)$ and its variance is at most $n/4$. Chebyshev's inequality puts all but $o(1)$ of the weighted probability inside the Taylor window. Consequently $\mathbb E[q(K)]/Q(\mu)\to e^{\alpha^2/4}$. Substitution of $\mu=n/2$ gives the claimed constant and exponent.
