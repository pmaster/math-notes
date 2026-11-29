# The starting index of Mathar's recurrence for A239230

Peter Master with OpenAI Codex, November 29, 2026.

R. J. Mathar's seven-step recurrence for A239230 holds for every $n\ge8$. The first index at which all eight sequence entries are defined is $n=7$. There the left side is $1\,138\,854\,670\,092$. The accompanying exact certificate uses all eight polynomial coefficients as printed in the entry. [OEIS A239230](https://oeis.org/A239230) and [verification script](verify.py).

Write $A(x)=-xV'(x)/V(x)$ for the generating series in the definition, where
$$
 V(x)=\frac{5+\sqrt{1-4x}-\sqrt{12x+2\sqrt{1-4x}+2}}4.
$$
All square roots are expanded with positive constant term. Introduce the parameter $h$ near $1$ by
$$
 x=\frac{4(h^2-1)}{(h^2+3)^2},\qquad
 V=\frac{h^2-2h+5}{h^2+3}.
$$
To verify the substitution, take $u=(h^2-1)/(h^2+3)$, so $x=u(1-u)$, $\sqrt{1-4x}=1-2u$, and the inner radical of $V$ is $8h/(h^2+3)$. The derivative $dx/dh$ at $h=1$ is $1/2$, so substituting $h$ detects identities of formal series at $x=0$.

Let $P_j(n)$ be the coefficient of $a_{n-j}$ in the quoted recurrence, $0\le j\le7$, and let $\theta=x\,d/dx$. Define
$$
 D(x)=\sum_{j=0}^7 x^jP_j(\theta+j)A(x).
$$
The coefficient of $x^n$ is the recurrence's left side, with negative-index terms omitted. In the rational parameter, $A=-(x/x')V'/V$ and $\theta=(x/x')\,d/dh$, with primes here denoting derivatives in $h$. Four differentiations suffice. Substitution and collection in the rational function field $\mathbb Q(h)$ give
$$
 D(x)=103948668000x^3-414143562744x^4-1058136530640x^5
       -801911343684x^6+1138854670092x^7 .
$$
The script forms each of the four iterates, subtracts this polynomial using the initial coefficients, and cancels the common denominator. Its exact numerator is zero. This proves the claimed starting index. Run the script with Python and SymPy.

The later coefficient-sum conjecture on the same entry was proved by Timothy Budd in February 2025. His proof expands the polynomial in the coefficient extraction as a finite geometric sum and compares the result with Kruchinin's double sum. [Budd's proof](https://mathoverflow.net/questions/488147/closed-form-for-a239230).

