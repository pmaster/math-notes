# Euler transforms of binary Lyndon words with a prescribed initial run

Peter Master with OpenAI Codex, November 28, 2026.

Let $T(n,k)$ count length-$n$ binary Lyndon words beginning with exactly $k$ zeros. With the usual constant term $1$, the Euler transform of column $k$ has generating function

$$
E_k(x)=\prod_{n\ge1}(1-x^n)^{-T(n,k)}
=\begin{cases}
1/(1-x-x^2),&k=1,\\
1+x^{k+1}/(1-x-x^2-\cdots-x^{k+1}),&k\ge2.
\end{cases}
$$

This proves the generalized Fibonacci assertion of A349802 with its initial indices specified. At positive degrees, column one transforms to $1,2,3,5,\ldots$; column two transforms to $0,0,1,1,2,4,\ldots$. Peter Luschny tabulated the corresponding inverse Euler transforms in A349903. The bounded-run necklace coding used below is due to Julian Gilbey, who explicitly identified the Fibonacci case and described the extension to arbitrary bounds. [A349802](https://oeis.org/A349802) · [A349903](https://oeis.org/A349903) · [Gilbey, *Permutation Groups, a Related Algebra and a Conjecture of Cameron*, Section 6](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/JACO/Volume19_1/wr68l4x68836477w.fulltext.pdf)

A Lyndon word is the lexicographically least rotation of a primitive word. When both letters occur, its leading zero run is a longest cyclic zero run: a rotation beginning with more zeros would be smaller. For each $k\ge0$, consider primitive necklaces with at least one $1$, all of whose zero runs have length at most $k$. Starting at any $1$, cut just before each $1$. The blocks are $1,10,\dots,10^k$, of weights $1,2,\ldots,k+1$. Their cyclic order recovers the original necklace. A rotation preserving the original word carries a $1$ to a $1$, so primitivity is equivalent to primitivity of the block necklace.

Write $b_{n,k}$ for the number of those primitive necklaces of weight $n$. If $S_k=x+x^2+\cdots+x^{k+1}$, then

$$
B_k=\prod_{n\ge1}(1-x^n)^{-b_{n,k}}=\frac1{1-S_k}.
$$

Indeed, $-\log(1-S_k)=\sum_{j\ge1}S_k^j/j$. A $t$-fold repetition of a primitive block necklace with $h$ blocks and weight $n$ has exactly $h$ distinct linear rotations. Its contribution at $j=th$ is therefore $h x^{nt}/(th)=x^{nt}/t$. Grouping by primitive necklaces gives the logarithm of the displayed product.

The quotient $B_k/B_{k-1}$ selects necklaces whose longest cyclic zero run is exactly $k$. The one-letter necklace $1$ cancels. The only primitive necklace without a $1$ is $0$, which belongs to column one and contributes a factor $1/(1-x)$ there. For $k\ge2$ the quotient is

$$
\frac{1-S_{k-1}}{1-S_k}=1+\frac{x^{k+1}}{1-S_k}.
$$

For $k=1$ the extra factor cancels $1-S_0=1-x$. Finally, $1/(1-S_k)$ counts ordered compositions with parts at most $k+1$, so its coefficients obey the $(k+1)$-step Fibonacci recurrence with precisely the indicated shifts. [A048887](https://oeis.org/A048887)
