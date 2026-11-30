# A boundary-angle estimate for hyperbolic penny graphs

Let $c(d)$ be the limiting maximum number of contacts per vertex for a packing of circles of diameter $d$ in the hyperbolic plane of curvature $-1$. Write $\varphi=(1+\sqrt5)/2$, and let $d(7)$ denote the edge length of the order-seven triangular tiling.

**Theorem.** For every $d\ge 0.6124821$ with $d\ne d(7)$, one has $c(d)<4-\varphi=c(d(7))$. At the semiregular diameter $\bar d(6)=0.762173254820934\ldots$, one has $c(\bar d(6))<2.377384$.

The original bound has threshold $0.661138087\ldots$ and leaves $\bar d(6)$ open. The theorem proves a range of Conjecture 2.6. It gives no all-$n$ comparison of the contact numbers in Conjecture 2.5. Equality at $d(7)$ follows from the tiling result stated just before Theorem 2.2. [Sagmeister and Swanepoel, *Penny graphs in the hyperbolic plane*](https://arxiv.org/html/2512.24832v1).

## Graph and area bounds

Set
$$
  \alpha=2\arcsin\!\left(\frac1{2\cosh(d/2)}\right),\quad
  A=\pi-3\alpha,\quad r=\tanh(d/2),\quad h=\arcsin r,\quad L=2h.
$$
Thus $\alpha$ and $A$ are the angle and area of an equilateral triangle of side $d$. The identities $L=2\arctan(\sinh(d/2))=2\arccos(\operatorname{sech}(d/2))$ follow from the right triangle identities.

Consider an extremal graph on $n\ge3$ points. Its geodesic embedding is planar and 2-connected, by the rotation and translation argument in the proof of Sagmeister and Swanepoel's Theorem 5.1. Its outer boundary is a simple, possibly nonconvex, equilateral polygon of $b$ sides. Let $T$ denote its area, $e$ its number of edges and $f_i$ its number of bounded $i$-gons. Put $F=\sum_{i\ge4}(i-3)f_i$. Their Lemmas 3.1 and 3.4 give
$$
 e=3n-3-b-F,\qquad T\ge(2n-2-b)A. \tag{1}
$$
There is a facewise version of the area inequality. Each bounded $i$-gon has area at least $(i-2)A$. Triangulate its simple boundary using its $i$ vertices, which is possible by passing to the Klein model. All distances between distinct vertices are at least $d$, and the boundary length is $id$. Apply the authors' Lemma 3.3 to this triangulated polygon. The sum of $i-2$ over bounded faces equals $2n-2-b$ by Euler's identity. Consequently each face with a verified positive surplus over $(i-2)A$ contributes its full surplus in (1). [Source, Lemmas 3.1–3.4](https://arxiv.org/html/2512.24832v1#S3).

## The ordinary polygon improvement

The area of a regular $b$-gon of edge length $d$, divided by $b$, is
$$
  2\arccos(k\cos(\pi/b))-2\pi/b,\qquad k=\operatorname{sech}(d/2).
$$
For $0<k<1$, the derivative of $t\mapsto\arccos(k\cos t)$ is less than 1 on $[0,\pi/3]$, since $k^2\sin^2t < 1-k^2\cos^2t$. The expression above is therefore less than $2\arccos k=L$. Polygonal isoperimetry gives $T<bL$. The boundary-angle argument below independently proves the weak form $T\le bL$ required in the limit. [Datta and Gupta, Theorem 1](https://arxiv.org/html/2409.06529v1#S1).

When $d$ is neither a triangular tiling diameter $d(k)$, $k\ge7$, nor a semiregular diameter $\bar d(k)$, $k\ge6$, the charging argument of Proposition 6.5 yields $b+3F\ge n$. Equations (1) then give
$$
 c(d)\le G_0(d):=\frac83-\frac{4A}{3(A+L)}.
$$
This is strictly better than the published $\gamma_5(d)$, since $L'(d)=\operatorname{sech}(d/2)<1$ for positive $d$, and $L(0)=0$. Its crossing of $4-\varphi$ is unique. Indeed, $A=\pi-6\arcsin(\cos h/2)$, where the argument of arcsine is $(\cos h)/2$. Its first and second derivatives in $h$ are $6\sin h/\sqrt{4-\cos^2h}$ and $18\cos h/(4-\cos^2h)^{3/2}$. Strict convexity and $A(0)=0$ imply that $A/L=A/(2h)$ strictly increases with $d$. Its limits are 0 and 1. Thus $G_0$ decreases from $8/3$ to 2. The certified crossing lies in $(0.64858722576850,0.64858722576852)$. [Source, Proposition 6.5](https://arxiv.org/html/2512.24832v1#S6).

In the Poincaré disk, a direct signed edge formula is also available. The one-form
$\eta=2\operatorname{Im}(\bar z\,dz)/(1-|z|^2)$ has exterior derivative the hyperbolic area form. For the automorphism $f_z(u)=(z+u)/(1+\bar z u)$, direct differentiation gives
$$
 f_z^*\eta-\eta=2\operatorname{Im}\frac{\bar z\,du}{1+\bar z u}
               =2\,d\arg(1+\bar z u).
$$
The geodesic from $z$ to $w$ is the image of the radial segment from 0 to $u=(w-z)/(1-\bar z w)$, along which $\eta$ vanishes. Thus
$$
 \int_{z}^{w}\eta=2\arg(1+\bar z u)=-2\arg(1-\bar z w).
$$
The arguments here are principal values because their real parts are positive. If the edge has length $d$, then $|u|=\tanh(d/2)=r$. The number $1+\bar z u$ lies on a circle centered at 1 of radius $|z|r<r$, so its absolute argument is less than $\arcsin r$. Summing over the oriented boundary gives $T<bL$ directly.

## Boundary-angle inequality

Let $t$ and $u$ be the initial and terminal Euclidean tangent directions of an oriented geodesic edge in the upper half-plane, measured from the positive horizontal direction. Put $I=\int dx/y$ along this edge. For hyperbolic arclength $s$, the tangent to a vertical line or a semicircle orthogonal to the real axis satisfies $dt/ds=-\cos t$, while $(dx/y)/ds=\cos t$. Thus $I=t-u$ using a continuous lift. With $z=e^{it}$, the differential equation is $z'=-i(z^2+1)/2$. Its solution over distance $d$ obeys
$$
 e^{iu}=\frac{z-ir}{1+irz},\qquad I=2\arg(1+irz).
$$
The second identity follows by dividing the first by $z$, and choosing the branch continuous from $d=0$. Since $1+irz$ lies on the circle of radius $r<1$ centered at 1, its argument lies in $[-h,h]$. In particular $I\le L$.

Set $g=|1+ir e^{it}|$, $g'=|1-ir e^{iu}|$, and $w=h-I/2\ge0$. Taking imaginary parts after rotation by $-h$ gives
$$
  g\sin w = r(1-\cos(t-h)).
$$
The identity $(1+ir e^{it})(1-ir e^{iu})=1-r^2$ yields $\arg(1-ir e^{iu})=-I/2$, and rotation by $h$ gives $g'\sin w=r(1-\cos(u+h))$. Also $gg'=1-r^2$ and $1-r\le g\le1+r$. The quadratic inequality $(g-(1-r))(g-(1+r))\le0$ gives $g+g'\le2$. Adding both sine identities and using $2\sin w\le2w=L-I$, we obtain
$$
 L-I\ge r\big[1-\cos(t-h)+1-\cos(u+h)\big]. \tag{2}
$$
This includes leftward and vertical edges.

Orient the simple boundary counterclockwise. Stokes' theorem gives $T=\oint dx/y$ since $d(dx/y)=dx\wedge dy/y^2$. At a given vertex let $\theta\in(0,2\pi)$ be the interior angle, let $u$ be the incoming terminal tangent and $t$ the outgoing initial tangent. The oriented turn is $t-u\equiv\pi-\theta\bmod 2\pi$. Define
$$
 D(\theta)=\operatorname{dist}(\pi-L-\theta,2\pi\mathbb Z)\in[0,\pi].
$$
The angles $t-h$ and $u+h$ have difference congruent to $\pi-\theta-L$. The sum of their cosines is at most $2\cos(D(\theta)/2)$, by taking the modulus of the sum of the corresponding unit vectors. Summing (2) gives
$$
 T\le bL-2r\sum_{v\in\partial G}\big[1-\cos(D(\theta_v)/2)\big]. \tag{3}
$$

Let $B$ count boundary vertices incident to at least one bounded nontriangular face. At each of the remaining $b-B$ vertices, $\theta=m\alpha$, where $m\ge1$ and $m\alpha<2\pi$. In the ranges where we use (3), $6\alpha<2\pi<7\alpha$. Put
$$
 D_*=\min_{1\le m\le6}D(m\alpha),\qquad
 H=2r(1-\cos(D_*/2)).
$$
Any smaller nonnegative certified value of $H$ also gives
$$
 T\le(L-H)b+HB. \tag{4}
$$

## The semiregular case

Here $d=\bar d(6)$. The angle of a square is $\beta=2\pi-5\alpha$. Every interior vertex is incident to a nontriangle, since $6\alpha<2\pi<7\alpha$. Double counting nontriangle corners gives $n-b+B\le4F$, because $i\le4(i-3)$ for every $i\ge4$.

Write $Q$ for the number of square faces and $S=6\alpha-4\beta$ for the surplus of one square. The facewise version of (1) gives $T\ge (2n-2-b)A+SQ$. We also have $n-b\le3F+Q$. To see this, transfer one unit of charge from each interior vertex to bounded nontriangles as in the source: divide it equally among incident faces of size at least five if any exist, and otherwise divide it among incident quadrilaterals. A nonsquare quadrilateral receives at most three units. Indeed, more than three would require at least three vertices each contributing a full unit. Both angles of that rhombus would have complements to $2\pi$ that are integer multiples of $\alpha$. In any such rhombus both angles lie strictly between $\alpha$ and $2\alpha$, as proved in Claim 6.6. Their difference is strictly smaller than $\alpha$, so both angles would be equal. A square receives at most four and each $i$-gon, $i\ge5$, receives at most $i\le3(i-3)$. The proof of Claim 6.6 therefore applies to every nonsquare rhombus at this diameter. [Source, Claim 6.6](https://arxiv.org/html/2512.24832v1#S6).

Using $S>0$, combine this charging inequality, (4), and the area lower bound. Then use $B\le4F-n+b$ on the right-hand side of (4). The result is
$$
 b+4F\ge n,\qquad Ub+VF\ge(2A+S+H)n-2A,
 \quad U=A+L+S,\quad V=4H+3S.
$$
The certificate verifies $U>V>0$. Multiply the first constraint by $(U-V)/(4U-V)$ and the second by $3/(4U-V)$, then add. The left side becomes $b+F$. In view of $e=3n-3-b-F$, passing to the limit gives
$$
 c(\bar d(6))\le\frac{11}{4}
 -\frac34\,\frac{2A+S/4}{A+L-H+S/4}<2.377384<4-\varphi. \tag{5}
$$
This calculation permits equality in all normalized graph constraints.

The same face counts apply on the entire interval $0.76217\le d\le0.76218$. A nonsquare rhombus still receives at most three units, and $6\alpha<2\pi<7\alpha$. For this interval use the actual square angle $\beta(d)=2\arcsin(1/(\sqrt2\cosh(d/2)))$. The real-ball certificate gives $A>0.2345$, $L<0.7445$, $S>0.0612$, and $H>0.0138$ throughout. Since $2n-2-b\ge0$ for $n\ge3$, $Q\ge0$, and $0\le B\le b$, the lower and upper area estimates imply
$$
2345(2n-2-b)+612Q\le7445b-138(b-B).
$$
Together with the two incidence inequalities and the edge identity, this implies $e\le(119/50)n$. The rational elimination is verified in **ContactBounds.lean**.


## Nonsquare rhombi below the ordinary threshold

Take $d\in[0.6124821,0.65]$. Throughout, $6<2\pi/\alpha<7$ and $d<\bar d(6)$. Give each interior vertex one unit of charge and each of the $B$ boundary vertices half a unit. Use the same distribution rule as above. Call a rhombus *marked* if it receives a full unit from an interior vertex, and let $Q$ count these faces. A marked corner has angle $\gamma=2\pi-m\alpha$. Since $\alpha<\gamma<2\alpha$ and $6<2\pi/\alpha<7$, the only possible integer is $m=5$. In particular a square is unmarked, since $\bar d(6)$ is the unique solution of $5\alpha+\beta=2\pi$.

The diagonals of a hyperbolic rhombus bisect its angles and meet orthogonally. Reflection in either diagonal swaps the two other vertices, since they are the two intersections of the respective equal-radius circles about the diagonal endpoints. The right triangle formed by half-diagonals and one side consequently gives $\cosh d=\cot(\gamma/2)\cot(\delta/2)$, where $\delta$ is the neighboring angle. Every marked rhombus has the same area surplus
$$
 S=2\pi-2\gamma-2\delta-2A,\quad
 \delta=2\arctan\left(\frac{1}{\cosh(d)\tan(\gamma/2)}\right).
$$
All rhombi receive at most three units: a total exceeding three would require three full contributors and hence a marked square by Claim 6.6. An unmarked rhombus receives at most two. For $i\ge5$, $i\le (5/2)(i-3)$. Counting charge twice therefore gives
$$
 n-b+B/2\le 3F,\qquad n-b+B/2\le (5F+Q)/2.
$$
Insert the second inequality and $T\ge (2n-2-b)A+SQ$ into (4). When $S\ge H\ge0$, discard the resulting nonnegative term $(S-H)B$. This gives
$$
 b+3F\ge n,\qquad Ub+VF\ge(2A+2S)n-2A,\quad
 U=A+L-H+2S,\quad V=5S.
$$
Here $U>V>0$ is certified throughout the interval. Form the nonnegative linear combination with multipliers $(U-V)/(3U-V)$ and $2/(3U-V)$. Use (1) and pass to the limit to obtain
$$
 c(d)\le\frac83-\frac23\,\frac{2A+S/3}{A+L-H+S/3}. \tag{6}
$$
The numerical certificate evaluates the right-hand side by outward-rounded real balls on closed subintervals. It is less than $2.38196599<2.381966<4-\varphi$ throughout. The finite correction $4A/(3U-V)$ incurred when adding the two constraints is less than 3 throughout. Consequently the same coefficient bounds $e/n$ for $n\ge3$.

## Coverage and numerical verification

On $[0.6124821,0.65]$, apply (6). Above $0.65$, ordinary diameters are handled by $G_0$. Formula (5) handles $\bar d(6)$. The remaining tiling and semiregular diameters are at or above $d(7)$, and the result at diameters larger than $d(7)$ follows already from the source's $\gamma_1$. Indeed, with $x=\pi/\alpha>7/2$, the function $x-\sqrt{(x-1)(x-3)}$ is strictly decreasing, because $(x-2)^2>(x-1)(x-3)$, and its value at $7/2$ is $4-\varphi$. The diameter $d(7)$ itself has equality by the authors' stated tiling result.

All numerical comparisons in the theorem use the companion script **certify_penny_bounds.py** with Python and python-flint 0.8.0. It brackets the semiregular diameter using the strictly decreasing function $5\alpha(d)+2\arcsin(1/(\sqrt2\cosh(d/2)))-2\pi$, checks both signs of the ordinary polygon threshold, and covers the lower interval by subdivision. Its decimal and rational endpoints are exact input to outward-rounded 180-bit real-ball arithmetic. The boundary-gap calculation tests $1\le m\le6$ and the three possible nearest multiples $0,\pm2\pi$. A lower bound on the gap gives a valid choice of $H$ in (4). [Python-FLINT real-ball arithmetic](https://python-flint.readthedocs.io/en/latest/arb.html).
