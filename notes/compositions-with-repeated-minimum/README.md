# Compositions with a prescribed number of smallest parts

Peter Master with OpenAI Codex, November 28, 2026.

Let $T(n,k)$ count the ordered compositions of $n$ in which the smallest part occurs exactly $k$ times. For every fixed integer $k\ge1$, with $\phi=(1+\sqrt5)/2$,

$$T(n,k)\sim\frac{n^k\phi^{n-2k-1}}{5^{(k+1)/2} k!}.$$

This proves the general conjecture of Václav Kotěšovec (2014). The source records the first ten columns as established. Arnold Knopfmacher and Augustine O. Munagi derived the bivariate generating function and studied the mean number of smallest parts in section 3.2 of their 2013 paper. John Tyler Rascoe recorded a bivariate formula on the sequence entry in 2024. Here we extract the leading coefficient asymptotic for every fixed positive multiplicity. [Smallest Parts in Compositions](https://doi.org/10.1007/978-3-642-30979-3_11) · [A238342](https://oeis.org/A238342) · [Column ten](https://oeis.org/A241870)

For minimum $m$, split the composition at its $k$ copies of $m$. Each of the $k+1$ gaps is an arbitrary ordered string of parts greater than $m$. Thus the ordinary generating function for the fixed column is

$$\sum_{m\ge1}\frac{x^{km}}{\bigl(1-x^{m+1}/(1-x)\bigr)^{k+1}}.$$

Write $\rho=1/\phi$. Choose $R>\rho$ so close to $\rho$ that $R^3/(1-R)<1$. This is possible because $\rho^2=1-\rho$. On $|x|\le R$ the sum over $m\ge2$ converges uniformly and absolutely, bounded by $\sum_{m\ge2}R^{km}/(1-R^3/(1-R))^{k+1}$. Its coefficients are $O_k(R^{-n})$.

The $m=1$ term is $x^k(1-x)^{k+1}/(1-x-x^2)^{k+1}$. Its closest pole is $\rho$ and its other pole is $-\phi$. The coefficient of $(1-x/\rho)^{-k-1}$ in the principal part at $\rho$ is

$$\rho^k\left(\frac{1-\rho}{\rho(1+2\rho)}\right)^{k+1}
=\rho^{2k+1}5^{-(k+1)/2}.$$

The leading contribution is this constant times $\binom{n+k}{k}\rho^{-n}$. The lower poles at $\rho$ contribute $O_k(n^{k-1}\rho^{-n})$. This gives the claimed equivalent and shows why parts with minimum two or more contribute an exponentially smaller fraction.
