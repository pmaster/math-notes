# The logarithms of Cigler's two triangular matrix families

Johann Cigler asked why the entries of the logarithm of each of his lower triangular matrices have the same factorial ratio, even when the parameter in the orthogonal polynomials changes. We prove both formulas. The common constants are the coefficients of the infinitesimal substitution associated with $f(x)=x/(1-x^2)$. This also gives the functional equation for their generating function. [Cigler's question](https://mathoverflow.net/questions/186352) · [Cigler's paper](https://homepage.univie.ac.at/johann.cigler/preprints/q-pol.pdf)

Fix $m\ge1$. Write $a_{n,n-2k}$ for an entry of either matrix in the question and $b_{n,n-2k}$ for the corresponding entry of its unipotent logarithm. For $0\le 2k\le n$ we obtain

$$
b_{n,n-2k}=a_{n,n-2k}\,\gamma_k\,\frac{(m+n-2k)!}{(m+n-k-1)!}.
$$

Here $\gamma_0=0$ and the next seven constants are $1,-1,3,-14,80,-468,2268$. The displayed form also applies when an entry of the second family vanishes.

## Reduction to substitution

For the second family put

$$
w_u=r\lfloor u/2\rfloor\big(r\lfloor(u+1)/2\rfloor-1\big),\qquad
W(n,k)=\prod_{j=0}^{k-1}w_{n-2j}.
$$

Its entry is $W(n,k)(m+n-k-1)!/[k!(m+n-1)!]$, by expanding the binomial coefficient in the question. At $r=2$ one has $w_u=u(u-1)$, which gives the first family exactly. Work first over $\mathbb Q(r)$. Choose $H_0=H_1=1$ and $H_u=w_uH_{u-2}$ for $u\ge2$, and put $D_n=H_n/(m+n-1)!$. With $s=m+n$ we have

$$
a_{n,n-2k}=\frac{D_n}{D_{n-2k}}\binom{s-k-1}{k}.
$$

Let $T$ act on formal series by $Tg=g(f(x))$. In the monomial basis of the ideal $x^m\mathbb Q(r)[[x]]$, indexed by $x^{m+n}$ for $n\ge0$, the displayed binomial is precisely the matrix entry of $T$. Indeed, with $p=s-2k\ge1$,

$$
[x^s]f(x)^p=[x^{2k}](1-x^2)^{-p}=\binom{p+k-1}{k}.
$$

Consequently the matrix in the question is $DTD^{-1}$. All statements can be read modulo $x^{m+N+1}$ for any chosen last row $N$. Taking a matrix logarithm commutes with this diagonal conjugation because the logarithm is a finite polynomial on each truncation.

## The logarithm and its coefficients

Write $L=\log T$ on all formal series and $v=Lx$. Here is a short proof that $Lg=v g'$. On each truncation the operator $U=T-I$ is nilpotent, so $T^t=\sum_{j\ge0}\binom tj U^j$ is a polynomial in $t$. At every nonnegative integer $t$ this operator is an iterated substitution and preserves products. Thus the polynomial identity $T^t(gh)=(T^tg)(T^th)$ holds identically. Its derivative at zero is the Leibniz rule for $L$, since $\binom tj$ has derivative $(-1)^{j-1}/j$ there for $j\ge1$. A derivation of this form acts on monomials by $Lx^p=p x^{p-1}v$, which suffices on every truncation. This is the elementary substitution-logarithm argument of iteration theory. [Aschenbrenner, *Logarithms of iteration matrices*](https://www.mat.univie.ac.at/~maschenbrenner/pdf/zvonkine.pdf)

The series $v$ is odd and begins with $x^3$. Define $v(x)=xG(x^2)$, where $G(y)=\sum_{k\ge1}\gamma_k y^k/k!$. The $(n,n-2k)$ entry of $L$ on the ideal is therefore $(s-2k)\gamma_k/k!$. Conjugating back and using the binomial formula above yields the asserted factorial ratio. Every entry of the original matrix, its finite logarithm and the displayed identity is polynomial in $r$ with rational coefficients. Specialization therefore covers every positive integer $r$, including the zero factors at $r=1$.

Finally $LT=TL$ gives $v(x)f'(x)=v(f(x))$ by applying both sides to $x$. Substituting the expressions for $f$ and $v$ gives

$$
(1+y)G(y)=(1-y)G\!\left(\frac{y}{(1-y)^2}\right).
$$

For an explicit uniqueness check write $h_j=\gamma_j/j!$. We have $h_1=1$ since $T x-x=x^3+O(x^5)$. For $N\ge3$ the coefficient of $y^N$ in the functional equation gives

$$
2(N-2)h_{N-1}=-\sum_{j=1}^{N-2}\binom{N+j-2}{N-j}h_j .
$$

Thus $h_1$ alone fixes every coefficient, including $h_2=-1/2$. The sequence and the functional equation were already recorded. The diagonal conjugation identifies how both of Cigler's parameterized families produce them. [OEIS A179320](https://oeis.org/A179320) · [OEIS A027614](https://oeis.org/A027614)

The accompanying Python script computes both original entry formulas directly and checks their finite matrix logarithms against coefficients obtained from the functional equation. It includes $r=1$.
