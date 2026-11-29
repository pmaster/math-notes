# The generating function for four-leaf mobiles

Peter Master, with OpenAI Codex. November 28, 2026.

A mobile is an unlabeled rooted tree with its children ordered cyclically at each vertex. Reflections are distinguished unless a rotation identifies them. Let $T_k(x)$ count mobiles with $k$ leaves by total number of vertices. The following calculation proves the rational generating function R. J. Mathar proposed in 2011 for $T_4$. The bivariate cycle-index equation was already recorded for Christian Bower's parent triangle. [A055342](https://oeis.org/A055342), [A055340](https://oeis.org/A055340).

Put $u=x/(1-x)$ and abbreviate $A=T_1,B=T_2,C=T_3,D=T_4$. Removing an initial chain of unary vertices accounts for $1/(1-x)$; its final non-unary vertex accounts for $x$. For one leaf that vertex is itself a leaf, so $A=u$. Write $A_j=A(x^j)$ and $B_j=B(x^j)$. The root decompositions for two and three leaves give

$$
B=u(A^2+A_2)/2,\qquad C=u\big(AB+(A^3+2A_3)/3\big).
$$

For example, a pair of children with one leaf each is an unordered pair, counted by averaging the identity and the swap. A cycle of three one-leaf children has two nonidentity rotations, both of which fix precisely constant triples.

For four leaves the child leaf counts can be $(1,3)$, $(2,2)$, $(1,1,2)$ or $(1,1,1,1)$. In the triple case the two-leaf child singles out a unique starting position. In the four-child case a half-turn fixes two repeated pairs and each quarter-turn fixes a constant quadruple. Consequently

$$
D=u\left(AC+\frac{B^2+B_2}{2}+A^2B+
           \frac{A^4+A_2^2+2A_4}{4}\right).
$$

Substituting the first three expressions and collecting terms gives

$$
D=\frac{x^5(-1-x-5x^2-6x^3-9x^4-5x^5-2x^6-2x^7+x^9)}
{(1+x^2)(1+x+x^2)(1+x)^3(x-1)^7}.
$$

[verify.py](verify.py) checks this identity by exact rational-function cancellation with Python 3 and SymPy.
