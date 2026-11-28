# Upper bounds for ternary caps in dimensions eight, nine and ten

Peter Master with OpenAI Codex, November 28, 2026.

Let $r_3(d)$ be the largest cardinality of a subset of $\mathbb F_3^d$ containing no affine line. A single inequality for triples of integers gives

$$
r_3(8)\le763,\qquad r_3(9)\le2050,\qquad r_3(10)\le5569.
$$

The starting point is Thackeray's theorem $r_3(7)\le288$. Versluis obtained the respective bounds 771, 2070 and 5619 in 2017, starting from an upper bound of 291 in dimension seven. This note gives a uniform proof of the centroid inequality used in the accompanying dimension-eight argument and applies it in two further dimensions. [Thackeray, Theorem 4.2](https://arxiv.org/abs/2206.09804) · [Versluis, TU Delft](https://repository.tudelft.nl/record/uuid%3A6818b21f-038d-4700-afcd-e6dac79e7e82)

## The integer inequality

For comparison, with a cap bound $m$ in dimension $d-1$, the Bierbrauer–Edel recursion gives the integer part of $3^d(1+3m)/(3^d+3m)$ in dimension $d$. With the successive inputs $288$, $763$ and $2050$ used here, these integer parts are $764$, $2051$ and $5570$. The centroid inequality excludes each endpoint. [Bierbrauer and Edel, *Bounds on affine caps*](https://doi.org/10.1002/jcd.10000)

Let $a\le b\le c$ be integers with $a+b+c=2$. Exactly two entries have the same residue modulo three. Denote the remaining entry by $e$. If $D\ge c$, then

$$
L(D)=D(a^2+b^2+c^2-e-2)+3abc\ge0.
$$

The coefficient of $D$ is nonnegative. The exceptional entry contributes $e(e-1)\ge0$. If both other entries are nonzero, their squares sum to at least two. If exactly one is zero, their common residue forces the other to have absolute value at least three. If both are zero, $e=2$.

It therefore suffices to set $D=c$. Write $r=c-b\ge0$. Then $a=2-2c+r$, $c\ge1$ and $2r\le3c-2$. Expansion gives the following three expressions.

| $r\bmod 3$ | $e$ | $L(c)/c$ |
|---|---|---|
| 0 | $a$ | $r(3c-r-3)$ |
| 1 | $b$ | $(r-1)(3c-r-2)$ |
| 2 | $c$ | $(r-1)(3c-r-2)-r$ |

In the first row $r=0$ or $r\ge3$. In the second row $r\ge1$. In the third row $r\ge2$ and $3c-r-2\ge r$, so the expression is at least $r(r-2)$. This proves the inequality for all sizes.

## From triples to caps

Suppose a cap has $n=3s+2$ points, and every hyperplane contains at most $m$ of them. Translate its centroid to zero, which is possible because $n$ is invertible in $\mathbb F_3$. A nonzero linear functional partitions the cap into three slices of sizes $x,y,z$. Its two noncentral sizes are equal modulo three because the sum of all the functional values on the cap is zero. The remaining size $t$ therefore belongs to the slice through the origin.

Write $D=m-s$ and sort the three sizes. Apply the integer inequality to $a=x-s$, $b=y-s$, $c=z-s$, with $e=t-s$. Set

$$
P=\binom x2+\binom y2+\binom z2,\qquad Q=\binom x3+\binom y3+\binom z3.
$$

For the even values of $D$ below the inequality becomes

$$
C-(3s-D)P+3Q-\tfrac D2t\ge0.
$$

Indeed, twice the left side, expanded in $a,b,c$ using $a+b+c=2$, is $L(D)$. The constant $C$ is obtained by imposing equality at $(x,y,z)=(s,s,s+2)$.

Write $H_j=(3^j-1)/2$. There are $H_d$ directions of parallel hyperplanes. Every pair of cap points lies in a common slice in $H_{d-1}$ directions. Every triple does so in $H_{d-2}$ directions, since three cap points are affinely independent. Each nonzero point is on the central slice in $H_{d-1}$ directions, and zero is on it in every direction. Thus

$$
\sum P=H_{d-1}\binom n2,\qquad \sum Q=H_{d-2}\binom n3,\qquad \sum t\ge nH_{d-1}.
$$

The last column below is the resulting upper bound for the sum of the nonnegative left sides. Each negative value excludes a cap of that size. Any larger cap would contain one of the excluded size.

| $d$ | $n$ excluded | $m$ from the preceding dimension | $C$ | $3s-D$ | $D/2$ | Upper bound on the sum |
|---|---:|---:|---:|---:|---:|---:|
| 8 | 764 | 288 | 46,064,424 | 728 | 17 | −205,740 |
| 9 | 2,051 | 763 | 901,256,748 | 1,969 | 40 | −1,419,957 |
| 10 | 5,570 | 2,050 | 18,188,206,080 | 5,374 | 97 | −4,092,480 |

The [Python verifier](verify.py) recomputes the constants and the incidence totals using integer arithmetic. It also checks all 884, 4,840 and 28,324 admissible unordered triples, respectively. The [Lean proof](CentroidBound.lean) checks the uniform inequality and its translation to uncentered slice sizes. The finite-geometry counting argument is given above. The [dimension-eight note](../) gives a shorter proof using the enumeration alone.

Run `python verify.py` from this directory. With the repository's pinned Lean and Mathlib, run `lake env lean notes/ternary-cap-dimension-eight/upper-bounds/CentroidBound.lean` from the repository root.
