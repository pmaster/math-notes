# An additional diameter interval from adjacent rhombi

With the notation of **penny_density.md**, one also has $e_d(n)/n<2.38196599$ throughout
$$
 0.547858\le d\le0.6124821,\qquad n\ge1.
$$
Combining this interval with the bounds of the companion note proves $c(d)<4-\varphi$ for every $d\ge0.547858$ other than $d(7)$. This extension uses an additional incidence restriction that is unnecessary in the companion theorem.

Use the original marking of rhombi. A marked rhombus has a corner at an interior vertex where all the other bounded incident faces are triangles. Such a corner has angle $\gamma=2\pi-5\alpha$. The two adjacent corners have angle $\delta$, and the opposite corner has angle $\gamma$. Throughout this interval, $d<\bar d(6)$ and in particular $\delta\ne\gamma$.

**Two-corner restriction.** If an interior vertex at a $\delta$ corner of a marked rhombus belongs to precisely two nontriangles, both quadrilaterals, its second quadrilateral is unmarked. Otherwise its angle at the second rhombus is $\gamma$ or $\delta$. In the first case, summing the angles at the vertex would make $\delta=(5-m)\alpha$ for an integer $m$, contrary to $\alpha<\delta<2\alpha$. In the second case, $(2\pi-2\delta)/\alpha$ would be integral. The certificate verifies $2<(2\pi-2\delta)/\alpha<3$ throughout the stated interval.

Let $Q$ and $R$ be the numbers of marked and unmarked quadrilaterals, respectively, and put $P=\sum_{i\ge5}(i-3)f_i$. Thus $F=Q+R+P$. Give one unit to each interior vertex and $1/3$ to each boundary vertex adjacent to a bounded nontriangle, for total charge $N=n-b+B/3$. Under the original distribution rule from Proposition 6.5, marked rhombi receive at most 3, unmarked rhombi at most 2, and $i$-gons for $i\ge5$ at most $i\le(5/2)(i-3)$. Hence
$$
 N\le3Q+2R+(5/2)P=2F+Q+P/2. \tag{7}
$$

Now change the distribution only at an interior vertex in the two-corner restriction. Allocate $1/3$ to the marked $\delta$ corner and $2/3$ to the unmarked quadrilateral. This is unambiguous by the restriction. Under this rule, every marked $\delta$ corner receives at most $1/3$. Indeed it cannot be an interior vertex with a single nontriangle, since its angle differs from $\gamma$. A vertex adjacent to a bounded face of size at least five gives nothing to rhombi. An interior vertex sharing at least three nontriangles otherwise gives at most $1/3$ to each, while boundary vertices start with at most $1/3$. The remaining case is precisely the adjusted distribution. A marked rhombus therefore receives at most $2+2/3=8/3$, and an unmarked rhombus receives at most $4\cdot(2/3)=8/3$. Large-face charges are unchanged. We conclude that
$$
 N\le(8/3)(Q+R)+(5/2)P=(8/3)F-P/6. \tag{8}
$$
Equations (7) and (8) imply $P\le16F-6N$, $Q\ge4N-10F$, and $3b+8F\ge3n$.

Retain $\gamma,\delta,S,H,A,L$ as in the companion note's nonsquare calculation. Using $Q\ge4N-10F$ in the facewise area lower bound and $T\le(L-H)b+HB$ gives
$$
 Ub+VF\ge(2A+4S)n-2A,\qquad U=A+L-H+4S,\quad V=10S,
$$
where the nonnegative term $(4S/3-H)B$ has been dropped from the right. The certificate verifies $4S/3>H$ and $U>V>0$ on the full interval. Add this last inequality multiplied by $5/(8U-3V)$ to $3b+8F\ge3n$ multiplied by $(U-V)/(8U-3V)$. The left side is $b+F$. With the edge identity (1) the resulting coefficient of $n$ in the upper bound on $e$ is
$$
 \frac{21}{8}-\frac58\,\frac{2A+S/4}{A+L-H+S/4}.
$$
The additive constant is $-3+10A/(8U-3V)$. The companion certificate checks that the coefficient is less than $2.38196599$ and that the constant is negative on 126 closed subintervals covering $[0.547858,0.6124821]$. Graphs with one or two vertices satisfy the bound directly.
