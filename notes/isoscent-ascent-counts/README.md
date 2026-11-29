# Isoscent sequences with three and four ascents

Peter Master, with OpenAI Codex. November 28, 2026.

Colin Barker proposed rational generating functions for isoscent sequences with three ascents on May 4, 2019, and four ascents on May 5, 2019. Both formulas hold. In fact the generating function is rational for every fixed number of ascents. The two formulas are given as numerator and denominator coefficients, in increasing degree, in [3-ascents.json](3-ascents.json) and [4-ascents.json](4-ascents.json). [Three ascents](https://oeis.org/A243229), [four ascents](https://oeis.org/A243230).

An isoscent sequence begins with zero. If the latest value is $i$ and there have been $t$ equal adjacent pairs, the next value can be any integer $k$ from $0$ to $t+1$. An equality increases $t$ by one and a strict rise uses one ascent. These are the rules in the programs of Jörg Arndt and Alois P. Heinz. Tim Lantin gave a state-based proof of the related two-ascent formula. [Parent triangle](https://oeis.org/A242351), [Lantin's two-ascent proof](https://github.com/lefttosolve2/open-math-agents/pull/50891).

## Counting completions

Let $F_j(i,t)$ count continuations with exactly $j$ further ascents. Each letter has weight $x$. For now give each strict descent with $j$ ascents remaining an extra factor $1+s_j$, and put $d_j=x(1+s_j)$. The extra variables distinguish the contributions from successive stretches between ascents. Define

$$
L_d F(i,t)=F(i,t)-xF(i,t+1)-d\sum_{k=0}^{i-1}F(k,t).
$$

The terms subtracted here are the continuations starting with an equality or a descent. Thus $L_{d_0}F_0=1$ and for $j>0$

$$
L_{d_j}F_j(i,t)=x\sum_{k=i+1}^{t+1}F_{j-1}(k,t).
$$

These equations determine the series. At each length on the right only shorter continuations occur. The required series for nonempty words is $xF_j(0,0)$; the initial zero accounts for the factor $x$.

Both operations on the functions above preserve finite linear combinations of terms $u^i v^t$ with rational functions as coefficients and bases. First, for $u\ne1$ the sum for an ascent takes $u^i v^t$ to

$$
\frac{xu}{1-u}\,u^i v^t-\frac{xu^2}{1-u}(uv)^t .
$$

Second, for a term $a^i b^t$ on the right set $w=1/(1-xb)$ and $h=1+dw$. An explicit inverse is

$$
L_d^{-1}(a^i b^t)
=w b^t\left(\frac{a-1}{a-h}a^i+
              \frac{1-h}{a-h}h^i\right).
$$

Indeed, after taking out $b^t$, the generating series in the index $i$ of this solution is $w(1-y)/[(1-ay)(1-hy)]$. Multiplication by $(1-xb)-dy/(1-y)$ gives $1/(1-ay)$ as required. For the initial constant source this gives $F_0(i,t)=(1-x)^{-1}(1+d_0/(1-x))^i$.

For arbitrary fixed $j$, take a fresh indeterminate $s_j$ at every stage. All old bases $a,b$ are independent of $s_j$ and $h$ genuinely depends on it, so $a-h$ is nonzero. The term with $a=1$ has zero coefficient on $a^i$. Hence every surviving first base for the next ascent is different from one. All bases have constant term one in $x$. Although a coefficient in the decomposition may have a pole at $x=0$, its order is bounded independently of $i,t$, because there are finitely many terms. The inverse therefore agrees with the combinatorial solution by coefficient induction, starting below this uniform lower bound.

Setting the markers to zero recovers the original counts. To justify specialization at a removable singularity, substitute $s_j=\lambda_j s$ for generic independent $\lambda_j$. The original coefficient of each power of $x$ is a polynomial in $s$. If a reduced rational expression over $\mathbb Q(\lambda_0,\ldots,\lambda_j)(x)$ had a pole at $s=0$, clearing its denominator and evaluating coefficientwise at zero would force its reduced numerator to vanish there. Thus the constant Laurent coefficient at $s=0$ gives the required rational function of $x$. The auxiliary $\lambda_j$ disappear: after specialization the coefficients of $x$ are integers independent of them. Equivalently, specialize the finitely many $\lambda_j$ at any rational point avoiding the finitely many zero denominators in this calculation.

## The two identities

For three and four ascents take $s_j=(j+1)s$. At each step [verify.py](verify.py) checks the required nonzero denominators and combines equal bases. For the final ascent, a term $c u^i v^t$ in $F_{j-1}$ contributes

$$
\frac{cxu}{(1-xv)(1-xuv)}
$$

to $F_j(0,0)$. This follows either from the inverse at $i=0$ or by summing the possible initial equalities before the first ascent. There are seven terms to combine for three ascents and fifteen for four.

For each case the program extracts the constant Laurent coefficient in $s$, includes the initial letter and cross-multiplies against the proposed numerator and denominator. Every operation is exact integer polynomial arithmetic. The two series start respectively with $17x^6+229x^7+1819x^8$ and $2x^7+172x^8+3048x^9$. Run the certificate with Python 3 and the package python-flint.
