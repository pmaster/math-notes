# Every theta graph with shortest path length three is e-positive

A theta graph consists of three internally disjoint paths with common endpoints. For each partition of the number of vertices, its chromatic symmetric function assigns a coefficient in the elementary symmetric basis. Wang conjectured that all of these coefficients are nonnegative for every theta graph. The shortest-path cases of lengths one and two were previously proved. This note treats length three for arbitrary lengths of the other two paths. [Wang](https://arxiv.org/abs/2405.01166) and [Chen, He and Wang](https://arxiv.org/abs/2410.07581)

**Theorem.** If $a\ge b\ge3$, every elementary coefficient of $X_{\theta_{ab3}}$ is nonnegative.

## Published starting point

Let $n=a+b+2$, $B=b+2$, and $I=(i_1,\ldots,i_m)\vDash n$. Write $S_j=i_1+\cdots+i_j$, $S_0=0$. For $1\le k\le n$, write $T_I(k)=\min\{S_i:S_i\ge k\}-k$. Theorem 3.1 of Chen, He and Wang, [*Clocks are e-positive*](https://arxiv.org/html/2410.07581), combined with their Lemma 2.5, gives

$$
X_{\theta_{ab3}}=\sum_I w_I e_I F(I),\qquad
F(I)=T_I(2)+T_I(3)-T_I(B)-T_I(B-1)+\Delta_I(B),
\qquad w_I=i_1\prod_{j=2}^m(i_j-1).
$$

The function $\Delta_I$ is Wang's nonnegative quantity in equation (2.2) of that paper. To state it concretely, write $x=i_1$, $p=\min\{i:S_i\ge B\}$, $s=B-S_{p-1}$, $u=S_p-B$. Thus the crossing part has length $s+u$, with $s\ge1,u\ge0$. When $u\ge x$, $\Delta=s(u-x)$. When $u<x$, divide the interval from $B$ to $B+x$ at the part boundaries. Its pieces are

$$
(u,y_1,\ldots,y_k,t),\qquad t\ge1,\qquad u+\sum y_j+t=x.
$$

Keep the initial piece $u$ even if $u=0$. The $y_j=i_{p+j}$ are precisely the whole subsequent parts whose right endpoints are *strictly before* $B+x$. The terminal piece $t$ may be a whole part. Continue cyclically into the first part if $B+x>n$. Since $B<n$, the continued first part cannot become a $y_j$. Equation (2.2) gives $\Delta=e_2(u,y_1,\ldots,y_k,t)$, the sum of the products of distinct pairs of pieces.

Because $B=S_{p-1}+s$, we have $T_I(B)=u$ and $T_I(B-1)=0$ if $s=1$, or $u+1$ if $s\ge2$. Put $h=T_I(2)+T_I(3)$. A positive weight requires every noninitial part to be at least two. For such an $I$,

$$
h=\begin{cases}2x-5&x\ge3,\\ i_2-1&x=2,\\2i_2-3&x=1.\end{cases}
\tag{1}
$$

The two small cases have a second part since $n\ge8$.

## All parts at least two

Fix a partition with all parts at least two. All its orderings share $P=\prod_j(i_j-1)>0$. After division by $P$, the contribution of $I$ is $r(x)F(I)$, where $r(x)=x/(x-1)$. Set $\beta=0$ for $x\ge3$ and $\beta=i_2$ for $x=2$, so $h=2x-5+\beta$.

Call $I$ a donor if $u<x$. Each ordering $H$ with $u_H\ge i_1(H)$ is first assigned to the ordering obtained by reversing its prefix through the part that crosses $B$. This is the prefix reversal of Chen, He and Wang equation (4.7); the following argument establishes the complete partition into groups for these parameters.

For a donor $I$ as above, its assigned predecessors are exactly $H_j$ for $1\le j\le k$, obtained by reversing positions 1 through $p+j$ in $I$. Put $v_0=u,\ v_j=u+y_1+\cdots+y_j$ and $s_j=x-v_j$. Indeed the chosen prefix ends at $B+v_j$, with $v_j<x$, so after the reversal its last part $x$ crosses $B$. Its first part is $y_j$, and its crossing remainder $v_j$ is at least $y_j$. Conversely, let the crossing prefix of $H$ end at $B+u_H$, with $u_H\ge i_1(H)$. After reversal, the new first part $x=s_H+u_H$ exceeds $u_H$. Deleting the final part $i_1(H)$ of that prefix still leaves size at least $B$. Thus this last part is a whole $y_j$ after the donor's cut, ending at $B+u_H<B+x$; its index recovers $H$ uniquely. This also covers cuts on boundaries. Distinct $j$ yield distinct $H_j$, because their crossing prefixes end at the distinct sums $B+v_j$.

For the donor,

$$
F_0=2x-5+\beta-u-\mathbf{1}_{s\ge2}(u+1)+e_2(u,y_1,\ldots,y_k,t).
\tag{2}
$$

For its predecessor $H_j$, the crossing part is $x$, its offset is $s_j\ge1$, and its remainder is $v_j$. Its $\Delta$ is $s_j(v_j-y_j)=s_jv_{j-1}$. Substituting in (1) gives

$$
F_j=\begin{cases}
(s_j-2)v_{j-1}-6+\beta_j,&s_j\ge2,\\
y_j-5+\beta_j,&s_j=1 .
\end{cases}
\tag{3}
$$

Here $\beta_j=0$ unless $y_j=2$. For $y_j=2$, it is the previous part in the donor's ordering, namely $s+u$ when $j=1$ and $y_{j-1}$ otherwise. These are at least two. Each normalized predecessor contributes at least $-9$. For $y_j\ge3$ this follows from $F_j\ge-6,\ r(y_j)\le3/2$. For $y_j=2$ it follows from $F_j\ge-4,\ r(2)=2$.

### Donors with no whole part in the interval

If $k=0$, $\Delta=u(x-u)$. When $s=1$, (2) reduces to $2x-5+\beta+u(x-u-1)\ge0$, including $x=2$ since then $\beta\ge2$. For $s\ge2$ it gives

$$
F_0=(x-u)(u+2)-6+\beta .
$$

For $u=0$ this is nonnegative, and for $u\ge1,\ x-u\ge2$ it is nonnegative. The only possible negative donors therefore have $x=u+1$, $s\ge2$ and $x=2,3,4$. The maximum loss after multiplying by $r(x)$ is, respectively, $2,3,4/3$.

Move each such negative donor to the donor obtained by reversing its crossing prefix through $p$. After reversal, the first part is the former crossing part $s+u\ge u+2$, the crossing remainder is still $u$, and the crossing offset is $1$, since the crossing part is the old $x=u+1$. The crossing prefix ends at the same place in both orders. Reversing this prefix a second time recovers the source, so each recipient gets at most one additional negative term. Recipients have $s=1$ and are disjoint from the negative sources, which have $s\ge2$. Write $C(1)=2,\ C(2)=3,\ C(3)=4/3,\ C(u)=0$ otherwise. An upper bound for the additional loss of any recipient is $C(u)\mathbf{1}_{s=1,\ x\ge u+2}$.

For a recipient with $k=0$ and $u=1$, the first part is $x\ge3$; equation (2) gives $F_0\ge 2x-5+(x-2)\ge2$. For $u=2,3$, we have respectively $x\ge4,5$ and $F_0\ge 2x-5+u\ge5,8$. Hence it pays its extra term in every case.

### Donors with whole parts in the interval

When $k\ge1$, $x\ge3$, so $\beta=0$. Write $A=x-u=\sum y_j+t\ge2k+1$. Equation (2) gives the lower bound

$$
F_0\ \ge\ 2A-6+uA+\sum_{i<j}y_iy_j+t\sum_i y_i
\ \ge\ 2k^2+4k-4+u(2k+1).
\tag{4}
$$

For $k\ge2$ and $t=1$, the last predecessor has $s_k=1$, so its normalized loss is at most 3 by (3). Indeed $y_k=2$ gives $F_k\ge-1$, and $y_k\ge3$ gives $F_k\ge-2$ with $r(y_k)\le3/2$. The other $k-1$ predecessors cost at most 9 each. The baseline on the right of (4) exceeds $9k-6$ by $(2k-1)(k-2)$. For $t\ge2$, increasing $t$ from 1 to 2 adds at least $2+2k$ to the first right side of (4), so the baseline becomes $2k^2+6k-2$. It exceeds $9k$ by $(2k+1)(k-2)$. In both cases the remaining $u(2k+1)$ pays the possible extra loss, which is at most $3u$. Since $F_0\ge0$ and $r(x)>1$, all these groups have nonnegative total.

For $k=1$, put $y=y_1$. The lower bound in (4) before substituting the minimum piece lengths is
$$
L=2(y+t)-6+yt+u(y+t).
$$
The following table bounds the single predecessor's normalized loss using (3). In every row the possible extra loss is at most $3u$.

| Condition | Lower bound on $L$ | Upper bound on predecessor loss |
|---|---:|---:|
| $y\ge3,\ t=1$ | $5+4u$ | $3$ |
| $y\ge3,\ t\ge2$ | $10+5u$ | $9$ |
| $y=2,\ t=1$ | $2+3u$ | $2$ |
| $y=2,\ t\ge3$ | $10+5u$ | $8$ |

Each row pays the predecessor and the possible extra term. For the remaining case $y=t=2$, we have $x=u+4$ and $L=6+4u$. The predecessor loss is at most 8. The donor pays this and the possible extra loss because
$$
(u+4)(6+4u)-(u+3)(8+3u)=u(u+5)\ge0,
\qquad r(x)L\ge8+3u.
$$

This proves nonnegativity for every partition having no part equal to one. All grouping operations are rearrangements of the same parts, so they never mix partitions.

## Partitions containing a one

If a partition has two or more ones, its coefficient vanishes because every ordering then has a noninitial one. For a partition with exactly one, only orderings $I=(1,y,\ldots)$ have nonzero weight. They all have the same positive weight, the product of one less than each noninitial part. If $u=0$, then $F\ge2y-4$, since $\Delta\ge0$. For $u\ge1$, Wang's first case applies with $x=1$. Substitution gives

$$
F=\begin{cases}2y-4,&s=1,\\2y-6+(s-2)(u-1),&s\ge2.\end{cases}
$$

Consequently negative terms must have $y=2$, $s\ge2$, and $L=s+u\ge3$. The crossing part $L$ occurs at $p\ge3$, because the first two parts sum to only 3 while $B\ge5$. A deficit of 2 occurs exactly for $u=1$ or $u=L-2$; a deficit of 1 occurs only for $L=5,u=2$. Reverse positions 2 through $p$, leaving the first 1 in place. The new ordering has second part $L\ge3$, so the recipients are disjoint from the negative sources.

In a fixed recipient with second part $L$, a predecessor must end its reversed block at a prefix of size $B+u$ with last part 2. That prefix determines the predecessor uniquely, and the sizes of any two such prefixes differ by at least 2. For $L=3$, only $u=1$ is possible. The recipient's prefix ending at $B+1$ ends in a 2, so its crossing offset is 1 and its own $F=2L-4=2$, paying that loss. For $L=4$, possible values 1 and 2 cannot both occur, so total loss is at most 2. The recipient always has $F\ge2L-6=2$. For $L=5$, possible values 1 and 3 each cost 2, while value 2 costs 1 and cannot coexist with either 1 or 3. For $L\ge6$ there are just the two values 1 and $L-2$. In both cases $L\ge5$ total cost is at most 4, paid by $F\ge2L-6$. This proves the single-one case.

The proof includes a composition of length one: its first part is $n\ge8$, so (1) applies, and it uses the same cyclic interval convention and $k=0$ calculation. A length-two positive-weight composition beginning with 1 cannot be a negative source since its second part is $n-1\ge7$. All arguments allow $a=b=3$ and place no upper bound on either parameter.

**Scope.** The graph expansion, the formula for $\Delta$, and the original prefix reversal are published. The $c=3$ predecessor formulas, the additional assignment of negative $k=0$ sources, the singleton assignment, and the resulting coefficient proof are derived here.


## Reproducibility

The argument above is symbolic. An additional exhaustive check compared the two published expansions and verified the assignments between orderings for all 81 eligible graphs on at most 24 vertices. An independent calculation started from the graph edges, used inclusion-exclusion over every edge subset and converted the resulting power sums to the elementary basis by Newton's identities. All coefficients agreed on all 71 theta graphs of orders four through thirteen under the original path-length conventions.

## Two coefficient formulas for arbitrary path lengths

For $a\ge b\ge c\ge1$ with $b\ge2$, let $n=a+b+c-1$ and fix $r\ge2$. The following exact coefficients follow from the same published expansion, including when $c\ge4$.

- If $n=mr$, take the partition $\lambda=(r^m)$ and put $\varepsilon=0$, $w=r(r-1)^{m-1}$.
- If $n=mr+1$, take $\lambda=(r^m,1)$ and put $\varepsilon=1$, $w=(r-1)^m$.

In both cases $m\ge1$. For $j\in\{a,b,c\}$, counted with multiplicity, let $t_j$ be the least nonnegative residue of $j-\varepsilon$ modulo $r$. Then

$$
[e_\lambda]X_{\theta_{abc}}=\frac{w}{2}\left(t_a(r-t_a)+t_b(r-t_b)+t_c(r-t_c)-(r-1)\right).
$$

For $\lambda=(r^m)$ the coefficient vanishes exactly when the three path lengths have residues $0,0,1$, in some order. For $\lambda=(r^m,1)$ the corresponding residues are $1,1,0$.

To derive the formula, put $A_I(j)=\sum_{k=1}^jT_I(k)$. Equation (3.4) of Chen, He and Wang and their reflection identity (Lemma 2.5) give a signed coefficient contribution

$$
w_I\bigl(A_I(a)+A_I(b)+A_I(c)-A_I(n)-(i_1-1)\bigr)
$$

for each ordering $I$. There is one ordering of nonzero weight in each of the two cases. In the second case its first part must be $1$. For equal parts, the overshoot over each full block runs from $r-1$ down to $0$. For $j\ge0$ and $t=j\bmod r$, twice its partial sum equals $j(r-1)+t(r-t)$. A leading singleton shifts the argument by one. Substitution gives the displayed formula. At least one residue $t_j$ is nonzero because their sum is congruent to $1$ or $-1$ modulo $r$. Each nonzero term $t_j(r-t_j)$ is at least $r-1$. Equality requires precisely one nonzero residue, and its value is fixed by the congruence.
