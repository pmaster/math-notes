# Every theta graph with two paths of length three is e-positive

Let $a\ge3$ and $n=a+5$. Write $I=(i_1,\ldots,i_m)\vDash n$, with $w_I=i_1\prod_{j=2}^m(i_j-1)$. The published starting point is Chen, He and Wang, *Clocks are e-positive*, equation (3.4), [arXiv:2410.07581](https://arxiv.org/html/2410.07581). In their notation its specialization is

$$
X_{\theta_{a33}}=\sum_I w_I e_I (H(I)-D(I)),\qquad
H(I)=\Theta_I^+(1)+2\Theta_I^+(2)+2\Theta_I^+(3),\qquad D(I)=\sum_{k=1}^4\Theta_{\bar I}^-(k).
$$

Here $\Theta_I^+(k)$ is the distance from $k$ to the next weakly larger prefix sum of $I$, and $\Theta_I^-(k)$ is its distance to the previous weakly smaller prefix sum. Zero counts as a prefix sum. All arguments below are new derivations from that identity.

**No part equal to one.** For two or more parts, let $(x,z)$ be the first two parts and $(y,w)$ the last two read backwards. Then $H(I)=f(x,z)$ and $D(I)=g(y,w)$. The following table gives $f$ and $g$ at the same end of a composition. The entries follow by evaluating at positions 1 through 4.

| Type | Condition | $f(x,z)$ | $g(x,z)$ | Representative $x_0,f_0,g_0$ |
|---|---|---:|---:|---|
| A | $x=z=2$ | 3 | 2 | 2, 3, 2 |
| B | $x=2,z\ge3$ | $2z-1$ | 4 | 2, 5, 4 |
| C | $x=3$ | 4 | 4 | 3, 4, 4 |
| D | $x=4$ | 9 | 6 | 4, 9, 6 |
| E | $x\ge5$ | $5x-11$ | 10 | 5, 14, 10 |

Set $P=\prod_j(i_j-1)>0$, $r(x)=x/(x-1)$. In the sum of the terms for $I$ and its reversal, the coefficient of $P e_I$ is

$$
r(x)(f(x,z)-g(y,w))+r(y)(f(y,w)-g(x,z)).
$$

Replacing each endpoint by its representative gives a lower bound. For B this follows because $f\ge5$. For E the opposite tail value $h=g(y,w)$ stays fixed, and

$$
4x(5x-11-h)-5(x-1)(14-h)=(x-5)(20x-14+h)\ge0.
$$

The exact pairwise lower bounds, with the row and column types ordered A through E, are

$$
\begin{pmatrix}
4&4&1&10/3&1\\
4&4&2&14/3&5/2\\
1&2&0&11/3&7/2\\
10/3&14/3&11/3&8&26/3\\
1&5/2&7/2&26/3&10
\end{pmatrix}.
$$

All are nonnegative. A palindromic composition contributes half the displayed pair sum. Length two or three can share parts between its endpoint descriptions, which only restricts the available pairs. A one-part composition has $x=n\ge8$, $H=5n-11$, $D=10$, and positive weight.

**Exactly one part equal to one.** Only compositions $I=(1,J)$ have positive weight. Fix the multiset of parts of $J$, all at least 2. The weight $\prod_{j\in J}(j-1)$ is constant over its distinct orderings. If $J$ has at least two parts, write its first two as $z,w$. Since $\sum J=n-1\ge7$, the prefix sums needed to compute $D$ from the reverse never reach the leading 1. Reversing the entire residual ordering gives

$$
\sum_{J}(H(1,J)-D(1,J))=\sum_J (4z-6-g(z,w)).
$$

If $z=2$, a summand is zero for $w=2$ and $-2$ for $w\ge3$. If $z\ge3$, the summand is at least 2: its values are 2, 4 and $4z-16$ in the three cases $z=3, z=4, z\ge5$. Every negative ordering therefore pairs injectively with the nonnegative ordering obtained by swapping its first two parts. The images have second part 2 and first part at least 3, and their contributions pay the entire deficit. With one residual part $z=n-1\ge7$, the sole nonzero contribution has $H=4z-6$, $D=10$.

**At least two parts equal to one.** Every ordering has a 1 after its first part, and its weight vanishes. These three cases cover each partition of $n$ separately. Thus every elementary coefficient of $X_{\theta_{a33}}$ is nonnegative for all $a\ge3$, including $a=3$.
