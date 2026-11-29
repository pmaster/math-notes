# The growth of circular Carlitz compositions

Peter Master with OpenAI Codex, November 28, 2026.

Let $a_n$ be the number of cyclic-rotation classes of compositions of $n$ in which adjacent parts are unequal, including adjacency across the join. The one-part composition is allowed. We derive Vaclav Kotesovec's conjecture $a_n\sim \alpha^n/n$ from Petros Hadjicostas's exact generating function. Here $\alpha=1.7502412917\ldots$ is the exponential growth constant of ordinary Carlitz compositions. [OEIS A106369](https://oeis.org/A106369) · [A241902](https://oeis.org/A241902) · [Hadjicostas, *Cyclic, Dihedral and Symmetrical Carlitz Compositions of a Positive Integer*](https://cs.uwaterloo.ca/journals/JIS/VOL20/Hadjicostas/hadji5.html)

Set

$$
G(z)=1-\sum_{j\ge1}\frac{z^j}{1+z^j},\qquad
L(z)=\sum_{j\ge1}\log(1+z^j).
$$

Both are analytic for $|z|<1$, with logarithms continued from zero. The generating function for ordinary Carlitz compositions, including the empty composition, is $1/G(z)$. This follows from the Smirnov-word substitution: replacing each letter of weight $w_j$ in an adjacent-unequal word by a positive run gives unrestricted words, so substituting $w_j=z^j/(1+z^j)$ into the unrestricted word formula gives the Carlitz series. More explicitly, unrestricted words with letter weights $v_j$ have generating function $1/(1-\sum_j v_j)$, and contracting their runs gives adjacent-unequal words with letter weights $v_j/(1-v_j)$. Taking $v_j=z^j/(1+z^j)$ gives $1/G(z)$. [Flajolet and Sedgewick, *Analytic Combinatorics*, Example IV.15](https://ac.cs.princeton.edu/home/)

There is a unique zero $\rho\in(0,1)$ of $G$ on the real interval: the sum increases strictly from zero to infinity. Also $G'(\rho)<0$. For $|w|=r<1$,

$$
\operatorname{Re}\frac{w}{1+w}
=\frac{r\cos\theta+r^2}{1+2r\cos\theta+r^2}
\le\frac{r}{1+r}.
$$

The fraction increases strictly with $\cos\theta$ for $r>0$. Thus $G$ has no other zero in $|z|\le\rho$, since the inequality for $w=z$ is strict off the positive axis. The isolated simple pole of $1/G$ consequently gives ordinary composition growth constant $\alpha=1/\rho$.

Hadjicostas's formula, with $\varphi$ the Euler totient function, reads

$$
\sum_{n\ge1}a_nz^n
=\frac{z}{1-z}-
\sum_{s\ge1}\frac{\varphi(s)}s\bigl(\log G(z^s)+L(z^s)\bigr).
$$

Choose $R$ with $\rho<R<\sqrt\rho$ small enough that $G$ has no further zeros in $|z|\le R$. The function $G(z)/(1-z/\rho)$ is analytic and nonzero there, so its logarithm is analytic on a slightly smaller disk still of radius greater than $\rho$. For $s\ge2$ both $\log G(z^s)$ and $L(z^s)$ are analytic throughout that disk, and the sum converges normally because each summand is $O(R^s)$ for large $s$, uniformly in $|z|\le R$.

It follows that the circular series equals $-\log(1-z/\rho)$ plus a function analytic in a disk of radius strictly greater than $\rho$. Extracting coefficients gives $a_n=\rho^{-n}/n+O(r^{-n})$ for some $r>\rho$, proving the proposed equivalent.
