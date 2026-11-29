# Three-cell dissections with a distinguished cell

Peter Master with OpenAI Codex, November 28, 2026.

In a convex regular $n$-gon choose two noncrossing diagonals and distinguish one of the three resulting cells. Two choices are equivalent under rotations. For $n\ge5$ the number of classes is

$$
a(n)=\frac{(n-4)(2n^2-4n-5+(-1)^n)}8 .
$$

This is Colin Barker's 2017 formula for Andrew Howroyd's sequence. The count below also gives Barker's generating function and Jon Maiga's 2018 double sum. General polygon dissection counts are studied by Read and Lišonek. The marked cell and the choice of rotations as the symmetry group both matter here. [A295622](https://oeis.org/A295622) · [Read (1978)](https://doi.org/10.1007/BF03031688) · [Lišonek (1995)](https://www.cecm.sfu.ca/~lisonek/A6.html)

### Counting the fixed configurations

Write $D=n(n-3)/2$ for the number of diagonals. The identity rotation fixes $3(\binom D2-\binom n4)$ marked dissections: four vertices determine precisely one crossing pair, and every noncrossing pair determines three possible marks.

Suppose a nonidentity rotation fixes a dissection. A nonidentity rotation preserving a single diagonal must interchange its endpoints, so it must be a half-turn and the diagonal must be a diameter. Two distinct diameters cross, ruling out a rotation fixing both diagonals individually. If a rotation exchanges the diagonals, its square fixes them both. The square must therefore be the identity. This leaves just the half-turn when $n$ is even.

Under that half-turn each nondiameter diagonal is paired with a distinct parallel mate. They cut off two cells which the half-turn exchanges, and the third cell is fixed. Thus exactly one choice of mark is possible. There are $(D-n/2)/2=n(n-4)/4$ such pairs. Averaging the fixed counts over the $n$ rotations now gives

$$
a(n)=\frac{3}{n}\left(\binom D2-\binom n4\right)
       +{\bf1}_{2\mid n}\frac{n-4}{4}.
$$

Expansion yields the stated formula.

### Generating function and cumulative form

Extend $a(n)$ by zero for $n<5$. Substitution into the formula gives

$$
a(k+5)-2a(k+4)+a(k+3)=3+\operatorname{lcm}(k,2)\qquad(k\ge0).
$$

For $k=0,1$ the left side is $3,5$ using the extended values. For $k\ge2$ expand the cubic and use $\operatorname{lcm}(k,2)=k$ for even $k$ and $2k$ for odd $k$. Summing twice proves Maiga's formula

$$
a(n)=\sum_{j=0}^{n-5}\sum_{k=0}^j(3+\operatorname{lcm}(k,2)).
$$

The series for the second differences is $3/(1-x)+x/(1-x)^2+x(1+x^2)/(1-x^2)^2$, by writing $\operatorname{lcm}(k,2)=k+{\bf1}_{2\nmid k}k$. Multiply by $x^5/(1-x)^2$ to recover

$$
\sum_{n\ge5}a(n)x^n=
\frac{x^5(3+5x-x^2-x^3)}{(1-x)^4(1+x)^2}.
$$

Multiplication by the denominator gives the proposed six-lag recurrence at every $n>10$.
