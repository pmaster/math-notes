# Removing finitely many part types from a distinct vector partition

Peter Master with OpenAI Codex, November 28, 2026.

A distinct vector partition of $(n,n)$ is a finite set of nonzero pairs of nonnegative integers whose componentwise sum is $(n,n)$. For any fixed finite set $F$ of allowed part types, the fraction of these partitions avoiding all of $F$ tends to $2^{-|F|}$. Taking $F=\{(1,0),(0,1)\}$ proves the factor $1/4$ conjectured by Václav Kotěšovec in September 2026. [A398329](https://oeis.org/A398329) · [A219554](https://oeis.org/A219554)

A second proof uses finite Bernoulli products and exchangeability to obtain the full joint law for any fixed set of parts. [Elementary finite-deletion proof](ExchangeablePairs.md)

### An independent model

Let $\mathcal S=\mathbb Z_{\ge0}^2\setminus\{(0,0)\}$. Write $|v|_1=i+j$ for $v=(i,j)$. Independently include each $v\in\mathcal S$ with probability

$$
p_v=\frac{1}{1+e^{t|v|_1}},\qquad t>0.
$$

The set is finite almost surely since $\sum_v p_v<\infty$. Its total vector is $X$. Conditional on $X=(n,n)$, every partition has the same probability. Indeed, the odds for including a specified part are $e^{-t|v|_1}$ and their product on this event is $e^{-2tn}$.

For each $n\ge 1$ choose $t=t_n$ so that $\mathbb E X=(n,n)$. Symmetry makes the two mean coordinates equal. Each decreases continuously and strictly from infinity to zero as $t$ runs from zero to infinity. This follows by termwise monotonicity, convergence on closed subintervals of $t>0$, and summing any finite square of indices as $t\downarrow0$. Thus $t_n$ exists and tends to zero.

Let $X_F$ omit the variables indexed by $F$. We prove

$$
\Pr(X_F=(n,n))\sim\Pr(X=(n,n)).
$$

The fixed omitted variables have bounded total mean and covariance. We include details of the lattice estimate because coefficient ratios require control away from the center of the Fourier integral.

### The local estimate

For either vector sum $Y=X$ or $Y=X_F$,

$$
t^4\operatorname{Cov}(Y)\ \longrightarrow\
M=\int_{[0,\infty)^2} uu^\mathsf T
\frac{e^{u_1+u_2}}{(1+e^{u_1+u_2})^2}\,du.
$$

These are Riemann sums, with exponentially decreasing tails and a continuous integrand. The quadratic form of $M$ is strictly positive on every nonzero vector because a nonzero linear function is nonzero on an open subset of the quadrant. The sum of the absolute third moments of the centered summands is $O(t^{-5})$: a term of norm at most $i+j$ has third moment at most $2(i+j)^3e^{-t(i+j)}$, and there are $k+1$ pairs of weight $k$. After scaling by $t^2$ this third-moment sum is $O(t)$. The Lyapunov central limit theorem in each fixed direction therefore gives

$$
\mathbb E e^{\,i t^2 s\cdot(Y-\mathbb E Y)}
   \longrightarrow e^{-s^\mathsf T M s/2}
$$

for fixed real $s\in\mathbb R^2$. One can truncate the independent sums at $i+j\le t^{-2}$ before applying the theorem: the omitted moments decay faster than any power of $t$.

For $\theta=(\theta_1,\theta_2)\in[-\pi,\pi]^2$ write $\phi(\theta)=\mathbb E e^{i\theta\cdot Y}$. Put $L=\lfloor1/t\rfloor$. On the square $L\le i,j<2L$, the probabilities stay in a fixed compact subinterval of $(0,1)$, and for all sufficiently small $t$ no index belongs to $F$. Since $|1-p+pe^{ix}|^2=1-2p(1-p)(1-\cos x)$, for an absolute constant $c>0$,

$$
|\phi(\theta)|\le
\exp\left[-c\sum_{L\le i,j<2L}(1-\cos(i\theta_1+j\theta_2))\right].
$$

Write $r=\|\theta\|_\infty$. If $r\le\varepsilon/L$ with fixed small $\varepsilon>0$, then $1-\cos x\ge c' x^2$ throughout the square. Its quadratic sum is at least $c'' L^4 r^2$ for large $L$, since its rescaled matrix converges to the positive definite matrix $\int_{[1,2]^2}uu^\mathsf Tdu$. If $r\ge C/L$ with fixed large $C$, the geometric sum in the coordinate attaining $r$ has modulus at most $\pi/r$ and the other geometric sum has modulus at most $L$. The cosine sum is therefore at most $L^2/2$ when $C\ge2\pi$. On the intermediate range, divide the sum of $1-\cos$ by $L^2$ and set $w=L\theta$. The Riemann sums converge uniformly on $\varepsilon\le\|w\|_\infty\le C$ to $\int_{[1,2]^2}(1-\cos(u\cdot w))\,du$. This continuous function is strictly positive on that compact set.

Fourier inversion at any lattice point $m$ with $m-\mathbb E Y=O(1)$ now gives

$$
\Pr(Y=m)\sim\frac{t^4}{(2\pi)^2}\int_{\mathbb R^2}e^{-s^\mathsf T M s/2}\,ds.
$$

Indeed, on $r\le\varepsilon/L$ substitute $\theta=t^2s$. The absolute value is bounded by an integrable Gaussian in $s$, since $Lt\to1$, and the bounded shift contributes a phase tending to one. Outside this region the integrand is $O(e^{-c'''L^2})$. The same positive constant applies to $X$ and $X_F$, with $m=(n,n)$ in both cases.

### Conditioning

Independence gives the exact identity

$$
\Pr(\text{avoid }F\mid X=(n,n))
=\prod_{v\in F}(1-p_v)\,
 \frac{\Pr(X_F=(n,n))}{\Pr(X=(n,n))}.
$$

The ratio tends to one by the local estimate. Each factor $1-p_v$ tends to $1/2$, proving the assertion for every fixed finite $F$.
