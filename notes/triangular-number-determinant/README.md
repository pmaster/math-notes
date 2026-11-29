# The triangular-number determinant in A192459

Peter Master with OpenAI Codex, November 28, 2026.

Lech Ratajczak proposed a determinant formula for Clark Kimberling’s sequence of polynomial remainders. We evaluate the determinant for every size. Set $b_s=s(s+1)/2$ and, for $1\le i,j\le m$, let $M_{ij}=b_{2j}$ if $i>j$ and $M_{ij}=b_{i+j-1}$ otherwise. Then

$$\det M=(-1)^{m-1}\frac{2^m m!+(2m-3)!!}{3},\qquad m\ge1,$$

with $(-1)!!=1$. [OEIS A192459](https://oeis.org/A192459)

Let $P_{ij}=\mathbf1_{i\le j}$, $U_{ij}=(i+j)\mathbf1_{i\le j}$ and $v_j=b_{2j}=j(2j+1)$. For $i\le j$ we have $(PU)_{ij}=\sum_{k=i}^j(k+j)=b_{2j}-b_{i+j-1}$. Thus $M=\mathbf1v^T-PU$. Both triangular matrices are invertible, $\det P=1$, $\det U=2^m m!$, and $P^{-1}\mathbf1=e_m$. The determinant formula for a rank-one update gives

$$\det M=(-1)^{m-1}2^m m!(z_m-1),\qquad z^T=v^T U^{-1}.$$

Triangular substitution says $\sum_{i=1}^j(i+j)z_i=j(2j+1)$. Subtracting two successive equations gives $2j z_j+\sum_{i<j}z_i=4j-1$ for $j\ge1$, where the equation at zero has both sides zero before subtraction. One further difference gives $2j z_j-(2j-3)z_{j-1}=4$ for $j\ge2$. Since $z_1=3/2$, this yields

$$z_m=\frac43+\frac{(2m-3)!!}{3\cdot2^m m!}.$$

Substitute this value in the determinant. To connect it to the original sequence, let $p_n(x)=x\prod_{j=1}^n(x+2j)$ and reduce modulo $x^2-x-2=(x-2)(x+1)$. The slope of the linear remainder is $(p_n(2)-p_n(-1))/3=(2^{n+1}(n+1)!+(2n-1)!!)/3$. This latter expression was already recorded by Václav Potoček in 2016. The determinant evaluation proves the proposed identity $a(n)=|\det M_{n+1}|$.
