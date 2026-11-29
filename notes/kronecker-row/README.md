# A generating function for fixed rows of reduced Kronecker coefficients

Peter Master with OpenAI Codex, November 28, 2026

For every nonnegative integer $i$, write $a_i(k)=\bar g^{(k)}_{(k,k),(k+i,k)}$. Then

$$\sum_{k\ge0}a_i(k)x^k=
\frac{x^i(1-x^{i+1})}{(1-x)^2(1-x^2)^2(1-x^3)}.$$

At $i=4$ this gives the missing row in Laura Colmenarejo's Table 3, OEIS A282044. The generating function Jean-François Alcover proposed in 2019 agrees through the published last term, $a_4(13)=93$. The next term is **122**. His fraction gives **127**. Colmenarejo's Theorem 2.5 describes the stable *diagonals*, with $j=k-i$ fixed and $k\ge2j$. The formula above also covers every entry past the stable part of each row. [OEIS A282044](https://oeis.org/A282044) · [Colmenarejo, Table 3 and Theorem 2.5](https://arxiv.org/abs/1604.00803)

## The coefficient calculation

Use alphabets $X,Y$ with two variables each and a third alphabet consisting of one variable $z$. Brion's reduced Cauchy identity says that the coefficient of $s_\lambda(X)s_\mu(Y)z^k$ in the following series is $\bar g^{(k)}_{\lambda,\mu}$:

$$\prod_{x\in X,y\in Y}\frac{1}{(1-xy)(1-zxy)}
 \prod_{x\in X}\frac{1}{1-zx}
 \prod_{y\in Y}\frac{1}{1-zy}.$$

See equation (10) of Briand, Rattan and Rosas. [On the growth of the Kronecker coefficients](https://arxiv.org/abs/1607.02887)

By the usual Cauchy identity, the first two products over pairs contribute Schur functions of shapes $\rho,\sigma$, each with at most two rows, in both alphabets. The second shape also contributes $z^{|\sigma|}$. Let $a,b$ denote the degrees from the last two products, which give one-row characters in $X,Y$. For $\lambda=(k,k)$ and $\mu=(k+i,k)$, comparing degrees yields

$$b=a+i,\qquad |\sigma|=k-2a-i,\qquad |\rho|=k+a+i.$$

The two-variable Schur character indexed by $(L+\ell,\ell)$ restricts on $SL_2$ to $V_L=\operatorname{Sym}^L(\mathbb C^2)$. Its degree $L+2\ell$ fixes the determinant factor. Set $\rho=(L+\ell,\ell)$ and $\sigma=(M+m,m)$. By the Clebsch–Gordan rule $V_L\otimes V_M$ contains one copy of each $V_h$ for $h=|L-M|,|L-M|+2,\ldots,L+M$.

In the $X$ alphabet the target has highest-weight difference zero. Tensoring with $V_a$ therefore requires $h=a$, with multiplicity one. This is possible precisely when there are nonnegative integers $p,q,r$ with

$$L=p+r,\qquad M=q+r,\qquad a=p+q.$$

These three integers are unique. In the $Y$ alphabet the target is $V_i$. On tensoring with $V_{a+i}$, the intermediate values allowed by that target are $a,a+2,\ldots,a+2i$. Since $a$ was already allowed in $V_L\otimes V_M$, the number in both lists is $1+\min(i,r)$.

The degree equations now reduce to

$$\ell=m+p+2q+i,\qquad k=2p+3q+r+2m+i.$$

Conversely every $p,q,r,m\ge0$ gives the required shapes and degrees, with precisely the multiplicity just calculated. Thus the row series factors as

$$\frac{x^i}{(1-x^2)^2(1-x^3)}
  \sum_{r\ge0}(1+\min(i,r))x^r.$$

The last sum is $(1+x+\cdots+x^i)/(1-x)$, proving the formula. In particular the rows agree with the previously known stable diagonal through $k-i=i$, the last point covered by $k\ge2(k-i)$.

## Checking the first disagreement independently

For $k=14$, the reduced coefficient can also be computed at symmetric-group size $N=96$, which exceeds the stability bound in Colmenarejo's Corollary 1.2. Use $\lambda=(68,14,14)$ and $\mu=(64,18,14)$. The permutation module on $r$-subsets has character $\sum_{j=0}^r [N-j,j]$ for $r\le N/2$. Frobenius reciprocity and the Littlewood–Richardson rule therefore give the coefficient of $[N-14,14]$ in $[\lambda]\otimes[\mu]$ by subtracting the two sums

$$\sum_{\substack{\alpha\vdash N-r\\\beta\vdash r}}
       c_{\alpha,\beta}^{\lambda}c_{\alpha,\beta}^{\mu}
       \quad(r=14,\ 13).$$

[verify.py](verify.py) counts three-row Littlewood–Richardson tableaux directly. The two sums are 431 and 309. Their difference 122 agrees with the row series. Multiplication of Alcover's proposed series by its denominator instead gives $2(93)-51-3(24)+4(16)=127$ at degree 14.


[Disproof.lean](Disproof.lean) kernel-checks the finite contradiction with the reduced coefficient defined by the two-variable Brion and Clebsch–Gordan sums above. The proof of the full row formula is the written argument.
