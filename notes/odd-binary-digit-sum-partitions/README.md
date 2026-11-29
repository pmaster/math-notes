# Partitions into integers of odd binary digit sum

Peter Master with OpenAI Codex, November 28, 2026.

Let $u(n)$ count partitions of $n$ into positive integers having an odd number of ones in binary. Let $v(n)$ count the partitions with the same restriction and with distinct parts. On July 6, 2025, Václav Kotěšovec conjectured their leading asymptotics, giving decimal approximations for the two constants. We obtain

$$
u(n)\sim C\frac{e^{\pi\sqrt{n/3}}}{n^{5/8}},
\qquad
v(n)\sim \frac{1}{2\sqrt[4]{12}}\frac{e^{\pi\sqrt{n/6}}}{n^{3/4}}.
$$

The constant $C$ has the convergent integral expression below. Its numerical value is $0.221864833958\ldots$, and the distinct-part constant is $0.268642482955\ldots$. [A067590](https://oeis.org/A067590) · [A116492](https://oeis.org/A116492)

## The two products

For $\Re z>0$ put $F(z)=\prod_{j\ge0}(1-e^{-2^jz})$. Uniqueness of binary expansion shows that $F(z)=\sum_{m\ge0}(-1)^{s_2(m)}e^{-mz}$, where $s_2(m)$ is the binary digit sum. If $S$ is the set of allowed positive integers, it follows that

$$
2\sum_{m\in S} e^{-mz}=(e^z-1)^{-1}+1-F(z).
$$

Write $U(z)=\prod_{m\in S}(1-e^{-mz})^{-1}$ and $P(z)=\prod_{m\ge1}(1-e^{-mz})^{-1}$. Expanding the logarithms by absolutely convergent series gives

$$
2\log U(z)=\log P(z)+\sum_{k\ge1}\frac{1-F(kz)}{k}.
$$

We estimate this identity uniformly on every closed sector $|\arg z|\le\theta<\pi/2$. Put

$$
h(w)=\frac{1-F(w)-e^{-w}}w,\qquad H=\int_0^\infty h(t)\,dt.
$$

As $w\to0$ in the sector, $F(w)=O_{\theta,L}(|w|^L)$ for each fixed $L$. To see this, bound its first $L$ factors by $2^j|w|$ using $1-e^{-v}=\int_0^1 ve^{-sv}\,ds$. Among the remaining factors with $2^j|w|\le1$, each has modulus at most one. Beyond this cutoff their product is bounded by $\prod_{\ell\ge0}(1+e^{-2^\ell\cos\theta})$. Thus $h(w)\to1$ uniformly at zero. At infinity, the binary series gives $F(w)=1+O_\theta(e^{-\Re w})$ and $h(w)=O_\theta(e^{-\Re w}/|w|)$.

Consequently $z\sum_{k\ge1} h(kz)\to H$ uniformly in the sector. Indeed these are Riemann sums along rays: the small-radius tails are uniformly bounded by a constant times their length, the large-radius tails have a uniform exponential bound, and the intermediate annulus gives uniform Riemann convergence by continuity. The integral along each ray equals the real integral by contour deformation with the same endpoint bounds. Summing $e^{-kz}/k$ separately now gives

$$
\sum_{k\ge1}\frac{1-F(kz)}{k}
=-\log(1-e^{-z})+H+o(1)=-\log z+H+o(1).
$$

Use the logarithm real on the positive axis. The ordinary partition product satisfies
$P(z)\sim (z/(2\pi))^{1/2}e^{\pi^2/(6z)}$ uniformly in these sectors. This follows from the Dedekind eta transformation, which expresses $P(z)$ as this quantity times $e^{-z/24}P(4\pi^2/z)$. The last product tends uniformly to one. [NIST DLMF, Dedekind eta transformation](https://dlmf.nist.gov/27.14)

Writing $A=\pi^2/12$ and $D=(2\pi)^{-1/4}e^{H/2}$, we obtain

$$
U(z)\sim D z^{-1/4}e^{A/z}.
$$

The distinct-part generating function is $V(z)=U(z)/U(2z)$, so

$$
V(z)\sim 2^{1/4}e^{A/(2z)}.
$$

## Passing to coefficients

Both series have nonnegative nondecreasing coefficients. For $u(n)$, add one part of size one. For $v(n)$, separate the factors for the powers of two. Every one of these powers belongs to $S$ and $\prod_{j\ge0}(1+q^{2^j})=1/(1-q)$ by binary expansion. The remaining product has nonnegative coefficients, so multiplication by $1/(1-q)$ takes their partial sums. Both generating series converge for $|q|<1$.

The coefficient form of Ingham's theorem applies. In its notation, a nondecreasing series with leading behavior $\lambda t^\beta e^{\gamma/t}$ at $q=e^{-t}$ and sector bounds $O_\theta(|z|^\beta e^{\gamma/|z|})$ at $q=e^{-z}$ has coefficients asymptotic to

$$
\frac{\lambda\gamma^{\beta/2+1/4}}{2\sqrt\pi}\,
n^{-\beta/2-3/4}e^{2\sqrt{\gamma n}}.
$$

Our uniform complex equivalents give the required bounds because $\Re(1/z)\le1/|z|$. [Bringmann, Jennings-Shaffer and Mahlburg, Theorem 1.1](https://arxiv.org/abs/1910.03036)

For $U$ the parameters are $(\lambda,\beta,\gamma)=(D,-1/4,A)$. Hence $C=D A^{1/8}/(2\sqrt\pi)$. For $V$ they are $(2^{1/4},0,A/2)$ and the constant simplifies to $1/(2\sqrt[4]{12})$. The accompanying script evaluates the real integral and compares the first coefficients with direct counts.
