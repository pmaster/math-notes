# Two recurrences for Kimberling's lattice paths

Peter Master, with OpenAI Codex. November 28, 2026.

R. J. Mathar proposed an order-ten recurrence for the row sums A026710 in June 2025 and an order-nine recurrence for the diagonal A026772 in June 2026. Both hold for every $n\ge 11$, the first index at which every term in either recurrence is defined. The coefficients $p_j(n)$ of $a(n-j)$, in increasing powers of $n$, are recorded in [A026710.json](A026710.json) and [A026772.json](A026772.json). [A026710](https://oeis.org/A026710), [A026772](https://oeis.org/A026772).

## Row sums with three permitted diagonal heights

Count paths from $(0,0)$ using $(1,0),(0,1)$ and a step $(1,1)$ allowed when the starting coordinates differ by at most one. The sequence $a(n)$ counts all endpoints with coordinate sum $n-1$. Equivalently, row $n$, column $k$ counts paths to $(k-1,n-k)$ for $1\le k\le n$. This indexing reproduces Kimberling's triangle, Mathar's program, and Greubel's Mathematica, PARI and Sage recurrences. The short name of the parent entry omits the case $k=(n+2)/2$, and its path formula uses a different column origin. At row four the tabulated triangle and these programs give $(1,5,5,1)$, where the literal short name gives $(1,5,4,1)$. Here we prove the recurrence for the sequence tabulated in A026710. [Parent triangle and programs](https://oeis.org/A026703).

Use height $j-i$ and weight $x$ per unit of total coordinate sum. Unit horizontal and vertical steps become the two nearest-neighbor moves. A diagonal becomes a loop of weight $x^2$ at heights $-1,0,1$. Without loops, the series for walks from height $a$ to height $b$ is $q^{|a-b|}/s$, where $s=\sqrt{1-4x^2}$ has constant term one and $q=(1-s)/(2x)$. Indeed these series satisfy $G_h=\mathbf1_{h=0}+x(G_{h-1}+G_{h+1})$, which determines every coefficient by induction on the length.

Let $u$ be the generating function of walks ending at zero and let $v$ count those ending at one (also minus one by reflection), all starting at zero. Decompose a walk at its last loop, including the option of taking no loop. The unrestricted tail gives

$$
(s-x^2)u-2qx^2v=1,\qquad
-qx^2u+[s-(1+q^2)x^2]v=q .
$$

The determinant has constant term one. Summing the unrestricted tail over all possible endpoints gives $1/(1-2x)$, since each unit step has two choices. Applying the same last-loop argument now gives the full row-sum series

$$
A_1(x)=\sum_{n\ge1}a(n)x^n=\frac{x[1+x^2(u+2v)]}{1-2x}.
$$

## An upper-half-plane diagonal

For the second triangle the diagonal step is allowed exactly at positive height $j-i$. Row $m$, column $k$ counts paths to $(k,m-k)$. Alekseyev proved the generating-function formula for these paths and gave the coefficient form in the parent entry. Write

$$
C=\frac{1-\sqrt{1-4x}}{2x},\qquad
S=\frac{1-x-\sqrt{1-6x+x^2}}{2x},\qquad
G=\frac1{1-x(C+S)} .
$$

For $m\ge 2k$ the triangle entry is $[x^k]GS^{m-2k}$. Setting $m=2n$ and $k=n-2$ gives $A_2(x)=\sum_{n\ge2}a(n)x^n=x^2GS^4$. This previously published generating function supplies the input to the certificate for Mathar's later recurrence. [Alekseyev's coefficient formula](https://oeis.org/A026769), [*On Enumeration of Dyck–Schröder Paths*](https://arxiv.org/abs/1601.06158).

## Exact recurrence certificates

Extend each sequence by zero below its first term. With $\theta=x\,d/dx$, the generating function of the proposed left side is

$$
R(x)=\sum_j x^j p_j(\theta+j)A(x).
$$

Indeed, the coefficient at $x^n$ is $\sum_j p_j(n)a(n-j)$. For the first path model calculate in $\mathbb Q(t)$ with $t=q$, $x=t/(1+t^2)$ and $s=(1-t^2)/(1+t^2)$. For the second calculate in $\mathbb Q(t,w)$ with $x=(1-t^2)/4$ and $w^2=t^4+22t^2-7$, choosing $t=1,w=4$ at $x=0$. These substitutions give $\sqrt{1-4x}=t$ and $\sqrt{1-6x+x^2}=w/4$ for the second model. In either field use $\theta=(x/(dx/dt))d/dt$. For $w^2=D(t)$ the derivative of $bw$ is $(b'+bD'/(2D))w$.

The following lists give **all** coefficients of $R$ in increasing degree through its last nonzero term.

| Sequence | Coefficients |
|---|---|
| A026710 | $0,2,8,3,-26,-18,22,-3,6,-4$ |
| A026772 | $0,0,-88175465821746840,211008386592555360,493712842007474400,54489994389387360,-1257592973468120856$ |

The finite arithmetic for these polynomial identities is in [verify.py](verify.py). Run it with Python 3 and SymPy. It differentiates the exact rational expressions, assembles the operator from the coefficient files and compares the resulting field elements to the displayed polynomials using exact equality. It also computes the low residual coefficients independently by the path recurrence. Since both polynomials have degree below eleven, every asserted homogeneous recurrence follows.
