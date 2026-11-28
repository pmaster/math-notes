# Transitive triples with few short cycles

Peter Master with OpenAI Codex, November 28, 2026.

Fix integers $r_1,r_2,r_3\ge2$ and $K\ge0$ with $s=\sum_i1/r_i<1$. Let $C_i$ be conjugacy classes in $S_n$. Suppose a member of $C_i$ has at most $K$ cycles of length less than $r_i$. Write $z_i$ for its centralizer order. If the three signs multiply to $+1$, then the number of **labelled transitive** triples $(x_1,x_2,x_3)\in C_1\times C_2\times C_3$ with $x_1x_2x_3=1$ is

$$
(2+o(1))\,\frac{(n!)^2}{z_1z_2z_3}.
$$

The error is uniform over these classes as $n\to\infty$ for fixed $r_i,K$. In particular every such triple of classes admits a transitive product-one realization once $n$ is sufficiently large. The proof does not give a numerical cutoff. For Zieve's order-two, order-three case one may take $(r_1,r_2,r_3)=(2,3,7)$. The resulting conclusion allows bounded counts of fixed points in the first two partitions, at most $K$ short cycles in the third partition, and arbitrary remaining lengths at least seven.

## The character sum

Choose $x_i$ independently and uniformly in $C_i$. By Frobenius's class multiplication formula,

$$
\mathbb P(x_1x_2x_3=1)=\frac1{n!}
 \sum_{\chi\in\operatorname{Irr}(S_n)}
 \frac{\chi(C_1)\chi(C_2)\chi(C_3)}{\chi(1)}.
$$

The symmetric group has real-valued characters. The trivial and sign characters contribute two when the product of the signs is positive. The Larsen–Shalev short-cycle bound gives $|\chi(C_i)|\le\chi(1)^{1/r_i+o(1)}$, uniformly in $\chi$ and $C_i$ under the fixed bound $K$. Put $\delta=1-s>0$. For all sufficiently large $n$ the sum of the absolute values of the other terms is bounded by $\sum_{\chi(1)>1}\chi(1)^{-\delta/2}=o(1)$. The last equality is Liebeck and Shalev's symmetric-group zeta estimate. Negative product sign makes the event impossible. These statements give an upper bound $D/m!$ on the identity probability for **all** allowed triples of degree $m\ge1$, for one constant $D=D(r_1,r_2,r_3,K)$. Take the uniform large-degree bound and enlarge $D$ for the finitely many smaller degrees. [Larsen and Shalev, *Characters of symmetric groups*](https://doi.org/10.1007/s00222-008-0145-7) · [Liebeck and Shalev, Theorem 1.1 and Lemma 3.1](https://www.ma.imperial.ac.uk/~mwl/fuchs.pdf)

## Excluding disconnected triples

Write $H_i(t)$ for the number of $t$-element invariant subsets of a member of $C_i$. It is the coefficient of $x^t$ in $\prod_{\ell}(1+x^\ell)$, where the product ranges over its cycles, counted with multiplicity. For a particular $t$-element set $B$, $\mathbb P(x_i B=B)=H_i(t)/\binom nt$. Conditional on all three preserving $B$ and on the three splits of their cycle types between $B$ and its complement, the six induced permutations are independent and uniform in their respective classes. This follows by counting pairs of restrictions for each split. Both sides inherit the bound of $K$ short cycles. Thus the conditional probability of product one is at most $D^2/[t!(n-t)!]$.

An intransitive triple has a common orbit of some size $1\le t\le n/2$. Sum the preceding estimate over choices of $B$ and divide by the unconditional product-one probability, which is at least $1/n!$ for large $n$. The conditional probability of intransitivity is at most

$$
D^2\sum_{1\le t\le n/2}\frac{H_1(t)H_2(t)H_3(t)}{\binom nt}. \tag{1}
$$

For $0<x\le1$, the at most $K$ short-cycle factors give a factor at most $2^K$. Every remaining length $\ell\ge r_i$ satisfies $(1+x^\ell)\le(1+x^{r_i})^{\ell/r_i}$. Hence
$$
H_i(t)\le 2^K x^{-t}(1+x^{r_i})^{n/r_i}.
$$
Taking $x^{r_i}=t/(n-t)$, put $v=t/n$ and $H(v)=-v\log v-(1-v)\log(1-v)$. This gives $H_i(t)\le2^K\exp(nH(v)/r_i)$. The elementary Stirling bounds yield $\binom nt\ge c(t+1)^{-1/2}\exp(nH(v))$ for $1\le t\le n/2$ and an absolute constant $c>0$. The $t$th summand in (1) is therefore at most a constant times

$$
\sqrt{t+1}\exp(-\delta n H(t/n))
 \le \sqrt{t+1}(t/n)^{\delta t}.
$$

For each fixed $t$ this tends to zero. Throughout the range it is bounded by $\sqrt{t+1}\,2^{-\delta t}$, a summable sequence. Thus (1) tends to zero uniformly. Conditional on product one, the transitivity probability tends to one. Multiplying by the total number $\prod_i(n!/z_i)$ of unconstrained triples and the identity probability gives the asserted count.

## Earlier results and scope

For three almost homogeneous classes of types $(r_i^{a_i},1^{f_i})$ with bounded $f_i$, Liebeck and Shalev proved a stronger result on the monodromy group, including generation of $A_n$ or $S_n$ with probability tending to one. The argument here also allows arbitrary mixtures of lengths at least $r_i$, including classes whose orders grow with $n$. It uses their counting method and the later Larsen–Shalev character bound. The invariant-subset estimate above controls transitivity when the long-cycle types vary. No claim of priority is made for the character estimates or the almost homogeneous case. [Liebeck and Shalev, Theorems 1.3, 1.9 and 4.4](https://www.ma.imperial.ac.uk/~mwl/fuchs.pdf)
