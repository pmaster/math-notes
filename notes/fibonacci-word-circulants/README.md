# Circulants at Lucas-length prefixes of the Fibonacci word

Peter Master with OpenAI Codex, November 28, 2026.

Let $D(q)$ be the determinant of the matrix whose successive rows rotate the first $q$ letters of $0100101001\ldots$ one step to the left. For the Lucas numbers $L_0=2,L_1=1$, we have

$$|D(L_j)|=L_{j-2}\qquad(j\ge3).$$

The starting index matters. The length-three prefix is $010$, so $|D(L_2)|=1$ while $L_0=2$. At Fibonacci indices the companion identity $|D(F_j)|=F_{j-2}$ holds for $j\ge2$, using $F_0=0,F_1=1$. These are the two assertions posed by Jeffrey Shallit. The Fibonacci-length determinant already occurs in Chuan's 2003 paper. Our step for Lucas lengths is the identification of the prefix below. [Question](https://oeis.org/A370724) · [Chuan, Theorem 5.1 and its Fibonacci example](https://www.fq.math.ca/Scanned/41-3/chuan.pdf)

Set $W_1=1$, $W_2=0$ and $W_{j+1}=W_jW_{j-1}$, so $|W_j|=F_j$. For $j\ge2$ the $W_j$ are nested prefixes of the infinite Fibonacci word. For $j\ge3$, the prefix of length $L_j=F_{j+1}+F_{j-1}$ consists of $W_{j+1}$ followed by the first $F_{j-1}$ letters of $W_j$, since the word begins with $W_{j+2}$. Those letters form $W_{j-1}$. The prefix is therefore $W_jW_{j-1}^2$.

In the free group on $0,1$, the pair $(W_j,W_{j-1})$ is a basis for every $j\ge2$. The initial pair is $(0,1)$, and $(a,b)\mapsto(ab,a)$ is reversible by elementary basis changes. The pair $(ab^2,b)$ is again a basis, by two elementary basis changes. Both the Fibonacci prefix and the Lucas prefix are consequently positive primitive group elements. Every such element is a cyclic rotation of a Christoffel word. [Kassel and Reutenauer, Sturmian morphisms and the braid group](https://arxiv.org/abs/math/0507219)

For completeness, a rotation of a binary Christoffel word of length $q>1$ with $p$ ones has a circulant determinant of absolute value $p$. Indeed $p$ and $q$ are coprime, and the ones of a lower mechanical representative occur when $jp\bmod q$ lies in the last $p$ residues. Their exponents modulo $q$ are an arithmetic progression of length $p$ and common difference $r=p^{-1}\bmod q$. Thus at each nontrivial $q$th root $\zeta$, the modulus of the word polynomial is $|(1-\zeta^{rp})/(1-\zeta^r)|$. Both exponents permute the nontrivial roots, so the product of the moduli is one. At the trivial root the value is $p$. Multiplying the circulant eigenvalues proves the claim. Rotating the first row and switching the direction of row rotation preserve the absolute determinant. [Reutenauer and Shallit, Christoffel matrices and Sturmian determinants](https://arxiv.org/abs/2409.09824)

The number of ones of $W_j$ is $F_{j-2}$ for $j\ge2$, by its recursion. The Lucas prefix at $j=3$ is $0100$, with one one. For $j\ge4$ its number of ones is $F_{j-2}+2F_{j-3}=L_{j-2}$. Applying the determinant formula proves both identities, with the one-letter case read directly.
