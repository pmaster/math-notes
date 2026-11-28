# At most 763 points in an eight-dimensional ternary cap

Peter Master with OpenAI Codex, November 28, 2026.

The [uniform proof in dimensions eight, nine and ten](upper-bounds/) derives the finite inequality below from an inequality for all integer triples and gives the additional bounds $r_3(9)\le2050$ and $r_3(10)\le5569$.

Let $r_3(d)$ be the largest size of a subset of $\mathbb F_3^d$ containing no three points on a line. We prove $r_3(8)\le 763$. A construction of Romera-Paredes and coauthors gives $r_3(8)\ge512$. The exact value remains open. [FunSearch, *Nature*](https://doi.org/10.1038/s41586-023-06924-6)

The input from lower dimension is Thackeray’s bound $r_3(7)\le288$. Versluis previously obtained $r_3(8)\le771$ from the then available seven-dimensional bound of 291. Substitution of 288 in the Bierbrauer–Edel recursion already gives 764. We exclude this remaining endpoint by counting the cap points in the hyperplanes through its centroid. [Thackeray](https://arxiv.org/abs/2206.09804) · [Versluis, chapters 3 and 4](https://repository.tudelft.nl/record/uuid:6818b21f-038d-4700-afcd-e6dac79e7e82) · [Bierbrauer and Edel](https://doi.org/10.1002/jcd.10000)

## The hyperplane through the centroid

It suffices to rule out a cap $S$ with exactly 764 points, since a subset of a cap is a cap. As $764\equiv2\pmod 3$, its centroid $764^{-1}\sum_{x\in S}x$ is defined in $\mathbb F_3^8$. Translate it to zero.

Each nonzero linear functional on $\mathbb F_3^8$ determines three parallel hyperplanes. There are $D_8=(3^8-1)/2=3280$ distinct directions, where $D_j=(3^j-1)/2$ counts nonzero forms in $j$ variables up to scalar multiplication. In one direction let $n_0,n_1,n_2$ count the points of $S$ in the three fibers, with $n_0$ corresponding to the hyperplane through zero. Applying the functional to the sum of the points gives $n_1+2n_2\equiv0\pmod3$. Hence $n_1\equiv n_2\pmod3$. The total of 764 prevents all three residues from being equal.

Thus the unordered triple of slice sizes determines the size $t=n_0$ of the central slice. It is the entry whose residue differs from the other two. A nonzero point lies in $D_7=1093$ central hyperplanes, and zero lies in all $D_8$. Counting incidences with the points of $S$ gives
$$
\sum_{\rm directions}t\ \ge\ 764D_7=835052.
$$

## A finite inequality in the slice sizes

The ordinary pair and triple incidence counts below also appear in the standard-diagram method for ternary caps. We add the number of points in the slice through the centroid, which can be read from the residues of the three slice sizes. [Thackeray, *The cap set problem and standard diagrams*](https://doi.org/10.1016/j.disc.2021.112558)

Write $a\le b\le c$ for the three slice sizes in any direction. Thackeray’s theorem gives $c\le288$, since each slice is a seven-dimensional cap. Set $P=\binom a2+\binom b2+\binom c2$ and $Q=\binom a3+\binom b3+\binom c3$. For every integer triple with $a+b+c=764$ and $0\le a\le b\le c\le288$, we have
$$
17t+728P\ \le\ 46064424+3Q.
$$

This finite claim can be checked by looping over $188\le a\le254$ and $a\le b\le288$, setting $c=764-a-b$ and keeping $b\le c\le288$. Exactly 884 triples survive. Equality holds at $(188,288,288)$, $(189,287,288)$, $(254,254,256)$ and $(254,255,255)$. The integer coefficients result from making the inequality tight at the first, second and fourth of these triples. [Exact Python check](verify.py) · [Lean certificate](Certificate.lean)

We now sum over the directions. Each unordered pair of points contributes to $P$ when the functional vanishes on their nonzero difference, which gives $D_7$ directions. Each unordered triple contributes to $Q$ when the functional vanishes on both differences from its first point. The two differences are linearly independent by the cap condition, so there are $D_6=364$ such directions. Consequently
$$
\sum P=\binom{764}{2}D_7=318572338,\qquad
\sum Q=\binom{764}{3}D_6=26947780496 .
$$
The finite inequality gives
$$
17\sum t\ \le\ 46064424(3280)-728(318572338)+3(26947780496)=13990144.
$$
But the central incidence bound yields $17\sum t\ge14195884$. This contradiction proves $r_3(8)\le763$.

Run the Python check with `python verify.py`. The Lean file checks the finite profile inequality and the contradiction from the summed bounds. The centroid and incidence arguments are given above. With Lean 4.33.1 and the pinned Mathlib in this repository, run `lake env lean notes/ternary-cap-dimension-eight/Certificate.lean` from the repository root.
