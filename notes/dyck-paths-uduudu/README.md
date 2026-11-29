# A fixed number of occurrences of UDUUDU in Dyck paths

Peter Master with OpenAI Codex, November 28, 2026.

Let $T(n,k)$ count Dyck paths of semilength $n$ with exactly $k$ occurrences of the consecutive steps $UDUUDU$, allowing overlaps. For every fixed integer $k\ge0$,

$$
T(n,k)\sim c_0\frac{\lambda^k}{k!}\,d^n n^{k-3/2},
$$

where $c_0,\lambda>0$ and $d=3.88215902686\ldots$ is the root specified in Vaclav Kotesovec's 2014 conjecture. The associated OEIS entries already give individual asymptotic estimates for small $k$. Asinowski and coauthors study general pattern-marked lattice paths, prove avoidance asymptotics and a Gaussian limit law, and discuss the case of a fixed number of occurrences in their concluding remarks. [A243366](https://oeis.org/A243366) · [Avoidance column A243412](https://oeis.org/A243412) · [Asinowski et al., Sections 6–7](https://doi.org/10.1007/s00453-019-00623-3)

## A generating function that records overlaps

Put $F(x,y)=\sum T(n,k)x^n y^k$ and $t=y-1$. Mark any subset of occurrences, giving each mark weight $t$. Summing over the subsets of the $k$ occurrences gives $(1+t)^k=y^k$. The maximal clusters of overlapping marked occurrences and the single uncovered steps give a unique decomposition of each marked path.

The pattern has four up-steps, net rise two, and precisely two nonempty proper borders, $U$ and $UDU$. Accordingly, a further overlapping mark appends either $DUUDU$ or $UDU$, in each case increasing the net rise by one. The first pattern has no negative prefix height. The appended $DUUDU$ can dip one below its starting height, but it starts at height at least two within the cluster. Thus every cluster stays at or above its initial height and may be contracted to a single positive jump. Expanding the jump recovers its marks, even if further, unmarked occurrences cross its boundary.

In an excursion made of positive jumps and down-steps, an initial jump of size $h$ is followed by $h+1$ excursions separated by the first down-steps reaching the successive lower levels. Give each up-step weight $x$. A single up-step contributes $xF^2$, and a cluster with $j$ appended marks contributes $t x^4 F^3[t(x^2+x^3)F]^j$. Hence

$$
F=1+xF^2+\frac{t x^4F^3}{1-t(x^2+x^3)F}.
$$

Writing $z=xF$, the resulting polynomial is

$$
P(x,z,y)=(z-x-z^2)(1-(y-1)x(1+x)z)-(y-1)x^2z^3.
$$

## The dominant singularity

At $y=0$, the discriminant in $z$ is $-(1+x^2)q(x)$, where

$$
q(x)=3x^8+8x^7+5x^6+2x^5+5x^4-12x^3+10x^2+2x-1 .
$$

There is precisely one zero $\rho$ of this discriminant in $|x|<3/10$, counted with multiplicity. On $|x|=3/10$, the modulus of $10x^2+2x-1$ is at least $1/2$. Its square is a concave quadratic in $\cos(\arg x)$, and the smaller endpoint value is $1/4$. The absolute sum of the remaining terms is less than $0.38$. Rouché's theorem gives one zero, since the comparison quadratic has just one zero in the disk. The signs of $q(1/4)$ and $q(13/50)$ place $\rho$ between these numbers.

For $0<x\le 3/10$,

$$
P(x,z,0)=-xz^3-(1-x-x^2)z^2+(1-x^2-x^3)z-x.
$$

Its derivative in $z$ has just one positive zero, between zero and one. For small positive $x$ the branch $z=xF(x,0)$ is the smaller of two positive roots. Indeed it starts near $x$, while $P(x,1/2,0)>0$ for small $x$ and $P(x,1,0)<0$. At $x=3/10$ the discriminant is negative. The cubic then has only one real root, which is negative by its signs at zero and at $-\infty$. Thus the two positive roots coalesce at $x=\rho$, with $z=\tau\in(0,1)$. There $P_{zz}<0$. The partial derivative

$$
P_x=-1+z^2-z^3+2xz(z-1)-3x^2z
$$

is negative on $0<z<1$. The equation $P=0$ gives $P_y=-x^2z^3/(1+x(1+x)z)<0$ at the double root. All subsequent derivatives of $P$ are evaluated at $(\rho,\tau,0)$.

The implicit function theorem applied to $P=P_z=0$ gives an analytic continuation of the branch point $\rho(y)$, with $\rho'(0)=-P_y/P_x<0$. At this simple quadratic collision, $F$ is analytic in $y$ and $\sqrt{1-x/\rho(y)}$, with first square-root term

$$
-b(y)\sqrt{1-x/\rho(y)},\qquad
b(0)=\frac1\rho\sqrt{\frac{2\rho P_x}{P_{zz}}}>0.
$$

This expansion follows by solving for $x$ as an analytic function of $z,y$ and inverting its nondegenerate quadratic maximum. The negative square-root branch is the smaller positive root for $y=0$. Away from this collision the branch at the origin continues in a slit disk of radius $3/10$ by the implicit function theorem. Indeed the leading cubic coefficient is $(y-1)x$, the branch at $x=0$ is regular, and for sufficiently small $y$ the discriminant has just the one simple zero inside that disk by continuity on its boundary. These facts also give analytic continuation of every fixed $y$-derivative in a disk dented at $\rho$.

## Extracting a fixed column

Set $\lambda=-\rho'(0)/\rho>0$. In the coefficient of $y^k$ of the square-root term, the most singular power of $1-x/\rho$ has exponent $1/2-k$ and coefficient $-b(0)\binom{1/2}{k}(-\lambda)^k$. Indeed it comes from differentiating the position of the branch point $k$ times using its first derivative. Differentiating $b$ or using a higher derivative of $\rho$ gives a larger exponent. Subsequent odd powers of the square root have initial exponent at least $3/2$, while even powers are analytic at the collision.

Singularity transfer for algebraic powers gives the asserted equivalent with $c_0=b(0)/(2\sqrt\pi)$ and $d=1/\rho$. The identity $\binom{1/2}{k}(-1)^k/\Gamma(k-1/2)=1/(k!\,\Gamma(-1/2))$ gives the same constant formula for $k=0$ and $k>0$. Finally, $-d^8q(1/d)=0$ is precisely the degree-eight equation in the conjecture. [Flajolet and Sedgewick, *Analytic Combinatorics*, Chapter VI](https://ac.cs.princeton.edu/home/)
