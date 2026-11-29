# The largest coefficient in the odd-exponent product

Peter Master with OpenAI Codex, November 28, 2026.

Václav Kotěšovec proposed the following equivalents in January 2023. The result addressed here is the first, for A039831. The second, A186860, already has a complete public Lean proof by gdyan2022. Including its shorter calculation illustrates the extra parity estimate that the odd-exponent product needs. For the second product use $1\le j\le n$ and degree $j-1$, as in the defining program. Write $[P]_{\max}$ for the largest coefficient of $P$. [A039831](https://oeis.org/A039831) · [A186860](https://oeis.org/A186860) · [Earlier proof for A186860](https://github.com/gdyan2022/open-math-agents/blob/fb9dabfa4d42fd53c4578af8312ca35372270de1/proofs/oeis-a186860.lean)

$$\left[\prod_{j=1}^n(1+q+q^3+\cdots+q^{2j-1})\right]_{\max}\sim 3n^n e^{-n},$$

$$\left[\prod_{j=1}^n(1+2q+\cdots+jq^{j-1})\right]_{\max}\sim
\frac{3^{3/2}\sqrt\pi\,n^{2n+1/2}}{2^{n-1}e^{2n}}.$$

### The probability at the peak

Normalize each factor by its value at one. Its coefficients become the distribution of an integer $X_j$. Take the variables independently and write $S=\sum_{j=1}^n X_j$, $\mu=\mathbb E S$ and $\sigma^2=\operatorname{Var}S$. The peak coefficient is the product at one times $\max_m \Pr(S=m)$.

In the odd-exponent product $X_j$ is uniform on $0,1,3,\ldots,2j-1$. Its variance is $j^2/3+O(j)$, by summing the first and second powers of the support. In the weighted product $\Pr(X_j=h)=2(h+1)/(j(j+1))$ for $0\le h<j$. The variance is $(j-1)(j+2)/18$. Consequently $\sigma^2\sim n^3/9$ and $\sigma^2\sim n^3/54$, respectively. In either case the sum of the absolute third centered moments is $O(n^4)$, since $|X_j-\mathbb E X_j|\le 2j$. Taylor expansion of the independent characteristic functions then gives, at each fixed real $s$,

$$\mathbb E\exp(is(S-\mu)/\sigma)\longrightarrow e^{-s^2/2}.$$

We prove the local estimate required for the largest coefficient. Each $X_j$ places probability at least $c/j$ on a block of $L\asymp j$ consecutive points of an arithmetic progression. Take step $d=2$ and the positive odd support in the first product, and step $d=1$ and the upper half of the support in the second. For $\phi_j(t)=\mathbb E e^{itX_j}$, expanding $1-|\phi_j(t)|^2$ as a sum with terms $p_a p_b(1-\cos((a-b)t))$ shows

$$1-|\phi_j(t)|^2\ \ge c'\left(1-\left|L^{-1}\sum_{r=0}^{L-1}e^{irdt}\right|^2\right)
\ \ge c''\min(1,L^2\operatorname{dist}(dt,2\pi\mathbb Z)^2).$$

For the second inequality write $v=\operatorname{dist}(dt,2\pi\mathbb Z)$. When $Lv\le1$, expand the squared modulus as the average over $r,s$ and use $1-\cos((r-s)v)\ge c(r-s)^2v^2$. On $1\le Lv\le 2\pi$, the normalized geometric sum has modulus bounded away from one uniformly for large $L$, by uniform convergence to $|\sin(u/2)/(u/2)|$ at $u=Lv$. When $Lv\ge2\pi$, the geometric sum bound $1/(L\sin(v/2))\le\pi/(Lv)$ suffices.

Multiplying over $n/2\le j\le n$ bounds the product in modulus by $\exp[-c n\min(1,n^2v^2)]$. In a fixed sufficiently small $O(1/n)$ neighborhood of zero this gives an integrable Gaussian bound after $s=\sigma t$. Outside those neighborhoods of the points $dt\in2\pi\mathbb Z$ the bound is exponentially small. For $d=2$ there is an additional peak at $t=\pi$ modulo $2\pi$. The first factor has modulus $|\cos(t/2)|\le |t-\pi|/2$ there. Keeping it in addition to the last-half product makes the integral at that peak $O(n^{-3})=o(1/\sigma)$.

Fourier inversion now gives $\limsup \sigma\max_m\Pr(S=m)\le1/\sqrt{2\pi}$ by taking absolute values. For $m$ a nearest integer to $\mu$, the remaining phase tends to one on the central scale. Dominated convergence gives equality in the limit. This argument does not require determining which coefficient is largest at each finite $n$.

The products at one are $(n+1)!$ and $n!(n+1)!/2^n$. Multiplying by $1/(\sqrt{2\pi}\sigma)$ and applying Stirling’s formula gives the two displayed constants.
