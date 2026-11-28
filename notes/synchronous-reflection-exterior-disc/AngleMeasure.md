# Why the disc and the ellipse have the same excursion angle measure

Peter Master with OpenAI Codex, November 28, 2026.

Burdzy, Chen and Jones asked for a direct way to deduce the exterior ellipse's vanishing Lyapunov coefficient from the disc's. Bálint Virág had already proved the value. We give a change of variables that works for every nonnegative observable of the pair of unoriented normals. Conversely, equality for the squared sine of the angle alone characterizes ellipses among smooth simply connected obstacles. For the original logarithmic coefficient, a [separate proof](../exterior-lyapunov-inequality/GlobalExteriorLyapunov.md) establishes nonnegativity and the ellipse equality case for every smooth simply connected obstacle. [Burdzy, Chen and Jones, Proposition 2.4 and Conjecture 2.5](https://arxiv.org/abs/math/0501486)

## Two changes of variables

Let $f$ be the conformal map from the exterior unit disc onto the exterior of a smooth Jordan domain, normalized at infinity by $f(z)=az+O(1)$, $a>0$. Assume a smooth boundary with nonvanishing boundary derivative, for example a real analytic Jordan curve. Pulling back boundary arclength by $f$ contributes $|f'(x)|$. In the excursion law at $f(x)$, division by the physical starting distance from the boundary contributes the reciprocal factor. Conformal invariance of harmonic measure then gives the joint excursion measure $dK/\pi$ in the circle parameter, with

$$
dK(x,y)=\frac{|dx|\,|dy|}{|x-y|^2},\qquad |x|=|y|=1,\quad x\ne y .
$$

The squared unit normal, which records its direction modulo sign, is
$$
q(x)=\frac{xf'(x)}{\overline{xf'(x)}}=x^2\frac{f'(x)}{\overline{f'(x)}}.
$$
The angle cost in the Lyapunov coefficient is $-\log(|q(x)+q(y)|/2)$.

For the disc, $q(x)=x^2$. For an axis-aligned ellipse, $f(z)=az+b/z$, where $0\le b<a$, and
$$
q(x)=m(x^2),\qquad m(u)=\frac{u-b/a}{1-(b/a)u}.
$$
The simultaneous action of a disc automorphism preserves $K$, because $|m(u)-m(v)|^2=|m'(u)||m'(v)||u-v|^2$. Squaring both arguments sends $K$ to $2K$. Indeed, for distinct $u,v$, choose square roots $x,y$. Summing the angular Jacobians over the four choices of signs gives
$$
\frac12\left(\frac1{|x-y|^2}+\frac1{|x+y|^2}\right)
=\frac{2}{|u-v|^2}.
$$
The pairs with $x=-y$ have measure zero. Thus the disc and ellipse both send $K$ to $2K$ under the map that records their two squared normals. Rotating an ellipse rotates both coordinates by the same unit complex number, which also preserves $K$. This proves equality for every nonnegative measurable test of the pair. The logarithmic cost yields the same excursion integral as for the disc, and the total signed curvature of each exterior boundary is $-2\pi$. The ellipse coefficient therefore vanishes.

## A single test which characterizes ellipses

Let $\alpha$ be the angle between the normals and set
$$
J_2(f)=\frac1\pi\iint \sin^2\alpha(x,y)\,dK(x,y).
$$
Write $q(e^{it})=\sum_{j\in\mathbb Z} c_j e^{ijt}$. Since $4\sin^2\alpha=|q(x)-q(y)|^2$, Fourier orthogonality gives
$$
J_2(f)=\pi\sum_j |j|\,|c_j|^2 .
$$
For a Fourier mode $x^j$, the integral of its squared difference quotient is $4\pi^2|j|$, by expanding the finite geometric sum. Different modes are orthogonal under simultaneous rotation of both circle variables. Smooth approximation gives the stated identity.

The normal turns once around a smooth Jordan curve, so $q$ has degree two. Integrating $\bar q\,dq/(2\pi i)$ gives $\sum_j j|c_j|^2=2$. Consequently
$$
J_2(f)=2\pi+2\pi\sum_{j<0}|j|\,|c_j|^2\ \ge\ 2\pi .
$$
Equality forces $q$ to extend holomorphically into the disc. The boundary function $\overline{f'(x)}$ also extends holomorphically there, since $f'$ is holomorphic on the exterior and finite at infinity. Hence $x^2 f'(x)=q(x)\overline{f'(x)}$ has no negative Fourier modes. The Laurent expansion of $f$ then reduces to $f(z)=az+b_0+b_1/z$. Exterior univalence and the nonvanishing boundary derivative give $|b_1|<a$. This boundary is an ellipse, including the circular case. The first part proves the converse.

Thus equality of the full excursion measures of the squared normals characterizes the same class of obstacles. For the original logarithmic functional, $-\log|\cos\alpha|\ge\tfrac12\sin^2\alpha$ gives the additional sufficient condition
$$
\Lambda(D)\ge \pi\left(\sum_{j<0}|j|\,|c_j|^2-1\right).
$$
In particular this bound is strictly positive whenever the weighted negative Fourier mass exceeds one.
