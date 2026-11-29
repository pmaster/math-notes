# The largest coefficient among squares of Gaussian binomials

Peter Master with OpenAI Codex, November 28, 2026.

For $0\le k\le n$ let $B_{n,k}(q)$ be the Gaussian binomial polynomial. Let $a_n$ be the largest coefficient of any $B_{n,k}(q)^2$. Then

$$a_n\sim\frac{\sqrt3\,2^{2n+2}}{\pi^{3/2}n^{5/2}}.$$

This proves Václav Kotěšovec’s 2023 conjecture. The normal approximation for the underlying word statistic is due to Canfield, Janson and Zeilberger. [A277346](https://oeis.org/A277346) · [Theorem 4.5 of the local limit paper](https://arxiv.org/pdf/0908.2089)

Write $b_j=[q^j]B_{n,k}$ with zero extension outside its support and $D=k(n-k)$. Symmetry gives $b_{D-j}=b_j$. For every $m$, Cauchy–Schwarz bounds $\sum_j b_j b_{m-j}$ by $\sum_j b_j^2$, with equality at $m=D$. Hence the maximum for a fixed $k$ is exactly $\sum_j b_j^2$.

Put $p_j=b_j/\binom nk$. This is the distribution of the inversion number $X$ of a uniform binary word with $k$ copies of its first letter. Its mean is $D/2$ and its variance is $\sigma^2=k(n-k)(n+1)/12$. Consider any sequence $k=k(n)$ with $k/n\to1/2$. The uniform local limit theorem for inversions in words gives

$$\sup_j\left|\sigma p_j-\varphi((j-D/2)/\sigma)\right|\to0,$$

where $\varphi$ is the standard normal density. The theorem’s size condition holds since both multiplicities are asymptotic to $n/2$. The ordinary central limit theorem in the same paper gives $(X-D/2)/\sigma\Rightarrow N(0,1)$. Multiplying the displayed estimate by $p_j$ and summing, then using bounded continuity of $\varphi$, gives

$$\sigma\sum_jp_j^2\longrightarrow\int_{\mathbb R}\varphi(x)^2\,dx=\frac1{2\sqrt\pi}.$$

Take $k_0=\lfloor n/2\rfloor$. Here $\binom n{k_0}\sim2^n\sqrt{2/(\pi n)}$ and $\sigma\sim n^{3/2}/\sqrt{48}$. This gives the proposed equivalent at $k_0$. Conversely, if $|k/n-1/2|\ge\epsilon$, the elementary entropy bound for $\binom nk$ makes even the total mass $\binom nk^2$ exponentially smaller than that central value. Every maximizing sequence therefore satisfies $k/n\to1/2$. Along it the same local estimate applies, its $\sigma$ is asymptotic to that at $k_0$, and $\binom nk\le\binom n{k_0}$. The lower and upper estimates agree.
