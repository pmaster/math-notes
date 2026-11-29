# The recurrence for the binomial Motzkin sum A344502

Peter Master with OpenAI Codex, November 28, 2026

Peter Luschny defined A344502 by a terminating hypergeometric sum. On November 2, 2021, R. J. Mathar proposed a four-lag recurrence. We prove that recurrence for every $n\ge4$ by giving a rational parametrization of the generating function. [OEIS A344502](https://oeis.org/A344502)

## From the sum to a coefficient

Let $M(t)=1+tM(t)+t^2M(t)^2$ be the ordinary generating function of Motzkin excursions, the nonnegative walks with steps $-1,0,1$ that begin and end at zero. The nonnegative walks with $n$ steps ending at height $k$ are counted by

$$H(n,k)=\sum_{2j+k\le n}
 \frac{(k+1)n!}{j!(k+j+1)!(n-k-2j)!}.$$

Indeed, for $j$ down steps there are $j+k$ up steps. Choose the positions of all nonzero steps and use the reflection principle on the remaining up-down walk. Splitting a walk at the last up-crossing from each height below $k$ gives $k+1$ excursions separated by $k$ up steps. Thus $H(n,k)=[t^n]t^kM(t)^{k+1}$.

The two consecutive half-integer factors in Luschny's terminating hypergeometric coefficient satisfy $4^j((k-n)/2)_j((k-n+1)/2)_j=(k-n)_{2j}$. After multiplying the hypergeometric series by one factor $\binom nk$, its $j$th term is exactly the summand of $H(n,k)$. The other factor $\binom nk$ remains. The binomial theorem now gives

$$a_n=\sum_{k=0}^n\binom nk H(n,k)
    =[t^n]M(t)(1+tM(t))^n.$$

## Rational parametrization

Put $\Phi(t)=1+tM(t)$ and let $T=x\Phi(T)$. Formal Lagrange inversion gives
$\sum_{n\ge0}x^n[t^n]M(t)\Phi(t)^n=M(T)/(1-x\Phi'(T))$.
For example, this follows by substituting $x=t/\Phi(t)$ in the formal residue for each coefficient of $M(T)/(1-x\Phi'(T))$. The derivative of $T=x\Phi(T)$ also gives $1/(1-x\Phi'(T))=xT'/T$.

Write $y=TM(T)$. The Motzkin equation gives $M(T)=1+y+y^2$ and $T=y/(1+y+y^2)$, whence

$$x=\frac{y}{(1+y)(1+y+y^2)},\qquad
A(x)=\sum_{n\ge0} a_n x^n=\frac{x}{dx/dy}\left(\frac1y-y\right).$$

Here $x=y+O(y^2)$, so it has a unique formal compositional inverse at zero.

## Verifying the recurrence

Let $P_j(n)$ be Mathar's coefficient of $a_{n-j}$ for $0\le j\le4$ and let $\theta=x\,d/dx$. Substitution of the two rational functions above gives the exact identity

$$\sum_{j=0}^4 x^jP_j(\theta+j)A=47988-225302x.$$

All five source polynomials are transcribed in [verify.py](verify.py). It checks the identity in $\mathbb Q(y)$, using $\theta=(x/(dx/dy))\,d/dy$ three times and clearing denominators. The coefficient of $x^n$ on the left is exactly the conjectured recurrence residual for $n\ge4$. The polynomial on the right has degree one. Run the check with Python and SymPy.

The [complete Lean proof](Proof.lean) starts from the factorial double sum and derives $a_n=[y^n](1-y^2)((1+y)(1+y+y^2))^n$. It proves the recurrence by an explicit polynomial identity and coefficient extraction. The file compiles with Lean 4.33.1 and Mathlib.

