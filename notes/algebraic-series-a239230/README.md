# The order-seven recurrence for OEIS A239230

Peter Master with OpenAI Codex, November 2026

R. J. Mathar conjectured a polynomial recurrence for A239230 on July 27, 2022. Its first valid index is $n=8$. An [earlier note](https://github.com/pmaster/math-notes/tree/68cf21ad83b0aaf4d671118be48d8863ddb531f8/notes/oeis-a239230) proved this recurrence and computed the residual at seven. This second derivation writes the sequence’s algebraic generating function in one rational parameter. The same parameter gives a short derivation of Mikhail Kurkov’s coefficient formula. Timothy Budd had already proved that formula in February 2025. [OEIS A239230](https://oeis.org/A239230) | [Budd’s proof](https://mathoverflow.net/a/488321)

## Rational parameter

Work in formal power series over $\mathbb Q$. In the notation of the sequence, let

$$
S=\sqrt{1-4x},\qquad T=\sqrt{12x+2S+2},\qquad
V=(5+S-T)/4,\qquad A=-xV'/V.
$$

The square roots have constant terms 1 and 2, respectively. Put $Q=1+z+z^2$ and set

$$
x=\frac{z(1+z)}{Q^2},\qquad
S=\frac{1-z-z^2}{Q},\qquad
T=\frac{2(1+2z)}{Q},\qquad
V=\frac{1+z^2}{Q}.
$$

Substitution verifies the two square identities and $4V=5+S-T$. The series $x(z)$ begins with $z$, so the substitution is invertible. These rational functions therefore describe the required branches. In the $z$ coordinate,

$$
A(z)=-\frac{x(z)V'(z)}{x'(z)V(z)},\qquad
\Theta=x\frac{d}{dx}=\frac{x(z)}{x'(z)}\frac{d}{dz}.
$$

## The recurrence

Let $p_0(n),\ldots,p_7(n)$ be the eight polynomial multipliers of $a(n),\ldots,a(n-7)$ in Mathar’s formula. The accompanying [exact verifier](check.py) lists all eight in its multipliers function. Applying their differential operator gives the following identity in $\mathbb Q(z)$, with $x=x(z)$ as above.

$$
\begin{aligned}
\sum_{j=0}^{7} x^j p_j(\Theta+j) A
={}&103948668000x^3-414143562744x^4\\
 &-1058136530640x^5-801911343684x^6
   +1138854670092x^7 .
\end{aligned}
$$

The verifier forms $A,\Theta A,\ldots,\Theta^4 A$ by differentiation in the rational function field, multiplies by the integer polynomial coefficients, and checks equality by exact arithmetic. Substituting back to $\mathbb Q[[x]]$, the coefficient of $x^n$ on the left is $\sum_{j=0}^{\min(n,7)}p_j(n)a(n-j)$ because $\Theta x^k=kx^k$. The right side gives zero at every $n\ge8$ and the nonzero residual $1138854670092$ at $n=7$.

To reproduce the rational function identity, install SymPy 1.14.0 and run the script.

    python -m pip install sympy==1.14.0
    python check.py

## Kurkov’s coefficient formula

Write $F=1-V=z/Q$ and $w=F/(1+F)=z/(1+z)^2$. For the Catalan series $C(w)=1+wC(w)^2$, the unique constant-one branch is $C(w)=1+z$. Direct substitution gives

$$
w=x C(w)(1-w)^2,\qquad
V=\frac{1-2w}{1-w}.
$$

For $n\ge1$, Lagrange inversion applied to $\log((1-w)/(1-2w))$ now yields

$$
a(n)=[w^{n-1}]\,C(w)^n \frac{(1-w)^{2n-1}}{1-2w}.
$$

Since $[w^i]C(w)^n=\frac{n}{n+2i}\binom{n+2i}{i}$, it remains to identify the coefficient of $w^{n-1-i}$ in the rational factor. Put $H_n(y)=(1+(1+y)^{2n-1})/(2+y)$, a polynomial of degree $2n-2$. Reversing its coefficients gives

$$
y^{2n-2}H_n(1/y)=\frac{y^{2n-1}+(1+y)^{2n-1}}{1+2y}.
$$

The $y^{2n-1}$ numerator term makes no contribution in degrees at most $n-1$. Replacing $y$ by $-w$ therefore identifies the desired coefficient with $(-1)^{n+i-1}[y^{n+i-1}]H_n(y)$. Summing over $0\le i<n$ is Kurkov’s formula. [Kurkov’s question and Budd’s earlier solution](https://mathoverflow.net/questions/488147/closed-form-for-a239230)
