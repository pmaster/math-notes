# A perimeter identity for the radius of gyration of lattice rectangles

Peter Master, with OpenAI Codex. November 28, 2026.

Every axis-parallel lattice rectangle with perimeter $2n$ has the **same** mean squared distance of its boundary lattice vertices from their centroid, namely $(n^2+2)/12$. This gives a direct proof of Jensen's 2005 numerical generating function (equation 15), T. D. Noe's 2007 coefficient conjecture and Colin Barker's 2017 recurrence for A121782. Jensen identified the function from a series expansion and explicitly invited rigorous proofs. [Jensen, equations 2, 3 and 15](https://arxiv.org/abs/cond-mat/0509714), [OEIS A121782](https://oeis.org/A121782).

Let the side lengths be positive integers $a,b$ with $a+b=n$. The $2n$ boundary vertices have centroid $(a/2,b/2)$ by central symmetry. Put $S(a)=\sum_{j=0}^a(2j-a)^2=a(a+1)(a+2)/3$, by the sums of the first powers and squares. Counting the two horizontal sides including their corners and the interiors of the two vertical sides, the sum of squared doubled displacements in the first coordinate is $2S(a)+2(b-1)a^2$. Interchanging $a,b$ gives the second coordinate. The polynomial identity

$$
3\,[S(a)+S(b)+(b-1)a^2+(a-1)b^2]=(a+b)^3+2(a+b)
$$

therefore gives the boundary mean by dividing the total doubled-coordinate sum by $4(2n)$.

Jensen's integer coefficient multiplies the mean squared radius by the squared perimeter and sums over rectangles up to translation. At half-perimeter $n\ge 1$ there are $n-1$ ordered choices of the side lengths. Thus

$$
a(n)=\frac{n^2(n-1)(n^2+2)}3 .
$$

Set $a(0)=0$. Multiplication of $\sum_{n\ge0}a(n)x^n$ by $(1-x)^6$ takes sixth backward differences, with negative-index coefficients zero. These vanish for $n\ge6$ because $a(n)$ is a polynomial of degree five. For $n=0,\ldots,5$ they are $0,0,8,18,12,2$. Hence the generating function is $2x^2(1+x)^2(4+x)/(1-x)^6$, and the order-six recurrence follows at every index specified in the entry.

[Proof.lean](Proof.lean) verifies both the closed coefficient formula and every coefficient of the generating-function identity from the boundary sums above in Lean 4.33.1.
