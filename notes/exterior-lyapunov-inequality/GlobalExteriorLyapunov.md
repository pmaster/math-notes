# The exterior Lyapunov coefficient vanishes exactly for ellipses

Peter Master with OpenAI Codex, November 28, 2026.

Let $D$ be the exterior of a bounded simply connected planar obstacle with $C^4$ Jordan boundary. The logarithmic excursion coefficient $\Lambda(D)$ of Burdzy, Chen and Jones is nonnegative, and $\Lambda(D)=0$ exactly when the boundary is an ellipse, including a circle. This proves both parts of their Conjecture 2.5. Bálint Virág's proof that every ellipse has coefficient zero appeared as their Proposition 2.4. The authors assumed a uniform bound on normal multiplicity and finitely many zero-curvature points with nonzero cubic contact. The proof here permits arbitrary changes of curvature and also treats flat segments. The question of a negative coefficient for a bounded multiply connected domain is their separate Problem 2.1(ii). [Burdzy, Chen and Jones, formula (1.3), Proposition 2.4 and Conjecture 2.5](https://arxiv.org/pdf/math/0501486)

## The circle theorem

Write $\mathbb T=\{z:|z|=1\}$, take ordinary arclength $|dx|$, and put

$$
dK(x,y)=\frac{|dx||dy|}{|x-y|^2},\qquad
E(q)=\iint_{\mathbb T^2}-\log\frac{|q(x)+q(y)|}{2}\,dK(x,y).
$$

**Theorem.** Every $C^1$ map $q:\mathbb T\to\mathbb T$ of positive degree $d$ satisfies $E(q)\ge E(z^d)=d\pi^2$. Equality holds exactly for finite Blaschke products of degree $d$, restricted to the circle. The integral may equal $+\infty$.

The exterior conformal map $f$, normalized by $f(z)=az+O(1)$ at infinity with $a>0$, extends to the boundary with nonzero derivative by conformal boundary regularity (the Kellogg–Warschawski theorem). The squared unit normal is $q(z)=z^2 f'(z)/\overline{f'(z)}$ on the circle. It is $C^1$ and has degree two by the turning theorem for a Jordan curve. Its two arguments represent twice the unoriented angle between tangent lines, so the logarithmic cost in $E$ is the one in BCJ.

For clarity about constants, the excursion endpoint density in the exterior disk is $|dy|/(\pi|x-y|^2)$, obtained by differentiating the Poisson kernel in the starting normal direction. Under $f$, arclength at the start contributes $|f'(x)|$, while conversion from physical to conformal normal displacement contributes $1/|f'(x)|$. The signed curvature of an exterior boundary integrates to $-2\pi$. Consequently $\Lambda(D)=-2\pi+E(q)/\pi$. The equality case in the circle theorem makes $q$ holomorphic in the disk. The function $\overline{f'}$ on the circle also extends holomorphically inside, by exterior Laurent expansion. Therefore $z^2f'=q\,\overline{f'}$ has no negative Fourier coefficients. It follows that $f(z)=az+b+c/z$, where $|c|<a$ by exterior univalence and the nonvanishing boundary derivative. This is an ellipse. Conversely such a map gives $q$ equal, up to rotations, to a disk automorphism applied to $z^2$, a Blaschke product of degree two.

## Four target arcs

For $0<\theta<\pi$ and $t$ modulo $2\pi$, divide the target circle at $t,t+\theta,t+\pi,t+\pi+\theta$. Write $A,B,C,D_0$ for the source preimages of the four successive open arcs. We use $D_0$ to distinguish the fourth set from the exterior domain. Put $K(S,T)=\int_{S\times T}dK$. The main estimate for a regular choice of the four cut values is

$$
\exp[-K(A,C)/d]+\exp[-K(B,D_0)/d]\le1. \tag{1}
$$

A regular value has finitely many preimages, all with nonzero angular derivative. By the one-dimensional Sard theorem almost every $t,\theta$ gives four regular values. For those values the four sets are finite unions of arcs up to the endpoints, and opposite color classes have disjoint closures.

Here is how (1) gives the circle inequality. Fix $x,y$, and let $s\in[0,\pi]$ be the absolute angular separation of $q(x),q(y)$. The set of $t$ such that $x\in B$ and $y\in D_0$ has arclength $(s-\theta)_+$. In fact, the two admissible arcs in the variable $t$ each have length $\pi-\theta$, with centers at separation $\pi-s$. For $x\in A,y\in C$ the admissible length is $(s-\pi+\theta)_+$. Write $\langle\cdot\rangle_t$ for averaging with $dt/(2\pi)$. The cost $L(s)=-\log\cos(s/2)$ has $L(0)=L'(0)=0$ and $L''(\theta)=1/[4\cos^2(\theta/2)]$, whence

$$
L(s)=\int_0^\pi (s-\theta)_+ L''(\theta)\,d\theta .
$$

This holds with value $+\infty$ for $s=\pi$. By Tonelli, $E(q)=2\pi\int_0^\pi L''(\theta)\langle K(B,D_0)\rangle_t\,d\theta$. Averaging with the expression obtained by $\theta\mapsto\pi-\theta$ and using the second length formula above gives, for $p=\sin^2(\theta/2)$,

$$
E(q)=\frac\pi4\int_0^\pi
\frac{p\langle K(B,D_0)\rangle_t+(1-p)\langle K(A,C)\rangle_t}
{p(1-p)}\,d\theta. \tag{2}
$$

For the identity map the two quantities $e^{-K(B,D_0)}$ and $e^{-K(A,C)}$ equal $p$ and $1-p$. Indeed the interaction of two opposite arcs of equal length $\ell$ is $-\log\cos^2(\ell/2)$, by integrating the mixed derivative of the log chord at their four endpoints. For $q(z)=z^d$ the interactions are $d$ times those values, by the Blaschke pushforward formula proved below. In particular, $E(z^d)=dE(\mathrm{id})$. Directly,

$$
E(\mathrm{id})=\pi\int_0^\pi
\frac{-\log\cos(s/2)}{\sin^2(s/2)}\,ds=\pi^2.
$$

The last equality is integration by parts with primitive $-2\cot(s/2)$; the two boundary terms vanish. Put $P=e^{-K(B,D_0)/d}$ and $Q=e^{-K(A,C)/d}$. By (1) and weighted arithmetic-geometric mean,

$$
p\log(p/P)+(1-p)\log((1-p)/Q)\ge-\log(P+Q)\ge0 . \tag{3}
$$

Subtracting the finite power-map baseline in (2) proves the inequality. Equality requires $P=p,\ Q=1-p$ for almost every regular quadrisection.

## An orthogonal matrix for alternating boundary points

Write $U,V,W,Z$ for the source fibers of the four successive cut values. Superscripts $+$ and $-$ distinguish the signs of angular derivatives. The starting and final endpoints of the union $A\cup C$ alternate in the source order. They form the sets

$$
X=U^+\cup V^-\cup W^+\cup Z^-,
\qquad Y=U^-\cup V^+\cup W^-\cup Z^+ .
$$

Choose a Cayley chart of the circle sending a point in the gap before a member of $X$ to infinity. In this chart the $2n$ finite endpoint coordinates interlace as $x_1<y_1<x_2<\cdots<x_n<y_n$. Let $P_X(z)=\prod_{x\in X}(z-x)$, and define $P_Y$ similarly. Interlacing and partial fractions give

$$
\frac{P_Y(z)}{P_X(z)}=1-\sum_i\frac{\alpha_i}{z-x_i},\qquad
\frac{P_X(z)}{P_Y(z)}=1+\sum_j\frac{\beta_j}{z-y_j},
\qquad \alpha_i,\beta_j>0 .
$$

For example $\alpha_i=|P_Y(x_i)/P_X'(x_i)|$, and $\beta_j=|P_X(y_j)/P_Y'(y_j)|$. The matrix $O_{ij}=\sqrt{\alpha_i\beta_j}/(x_i-y_j)$ is orthogonal. Evaluating the second expansion at two distinct roots $x_i,x_k$ and subtracting gives $\sum_j\beta_j/[(x_i-y_j)(x_k-y_j)]=0$. Its derivative at $x_i$ is $-1/\alpha_i$, so $\sum_j\beta_j/(x_i-y_j)^2=1/\alpha_i$. These identities give the required row inner products. [Interlacing characterization, Theorem 4 of *Orthogonal Cauchy-like matrices*](https://doi.org/10.1007/s11075-022-01391-y)

Write $R(S,T)=\prod_{s\in S,t\in T}|s-t|$. For $I\subset X,\ J\subset Y$ of equal cardinality, the Cauchy determinant and the residual formulas give

$$
|\det O_{I,J}|^2=
\frac{R(I,J^c)R(I^c,J)}{R(I,I^c)R(J,J^c)} . \tag{4}
$$

Indeed, the squared unscaled determinant is the product of the two squared within-set Vandermonde products for $I,J$, divided by $R(I,J)^2$. Multiplication by $\prod_{i\in I}\alpha_i\prod_{j\in J}\beta_j$ cancels exactly these three factors. Formula (4) still holds with the original circle chord distances, because the Cayley change multiplies each distance by one factor for each endpoint and these factors cancel separately. It also shows every square minor is nonzero.

For $I=U^+\cup V^-,\ J=U^-\cup V^+$, these are the starting and final endpoints of $A$, and their complements are the starting and final endpoints of $C$. For disjoint source arcs, integration of

$$
\partial_s\partial_t\log|e^{is}-e^{it}|=|e^{is}-e^{it}|^{-2}
$$

gives their interaction as the log of the two start-start and end-end chord products divided by the two cross products. Summing over all arc pairs and applying (4) yields $|\det O_{I,J}|^2=e^{-K(A,C)}$. For $I'=U^+\cup Z^-,\ J'=U^-\cup Z^+$ the two sets are instead the final and starting endpoints of $D_0$, with complementary final and starting endpoints of $B$. Hence $|\det O_{I',J'}|^2=e^{-K(B,D_0)}$.

## The common subspace of dimension $d$

Regard the rows as coordinates in $\mathbb R^X$, and identify a set of row indices with its coordinate subspace. For a column index set $T$, write $OT$ for the span of those columns, and let $\Pi$ denote orthogonal projection onto the subspace in its subscript. Let $F$ be the subspace supported on $U^+$ and orthogonal to $OU^-$. The signed degree formula gives $|U^+|-|U^-|=d$. The block on rows $U^+$ and columns $U^-$ has full column rank by (4), so $\dim F=d$.

The squared volume of the orthogonal projection of an orthonormal basis of $I$ onto $OJ$ is $|\det O_{I,J}|^2$. Start this basis with an orthonormal basis of $F$. Each later projected Gram–Schmidt distance is at most one, so the full volume is no larger than the volume for those first $d$ vectors. On $F$, projection onto $OJ$ equals projection onto $OV^+$. Consequently $e^{-K(A,C)}\le\det M$ with $M=\Pi_F\Pi_{OV^+}|_F$. The same argument for $I',J'$ gives $e^{-K(B,D_0)}\le\det N$ with $N=\Pi_F\Pi_{OZ^+}|_F$. The two target subspaces are orthogonal, so $0\le M,N$ and $M+N\le I_F$. Arithmetic-geometric mean of their eigenvalues gives

$$
e^{-K(A,C)/d}+e^{-K(B,D_0)/d}
\le\det(M)^{1/d}+\det(N)^{1/d}
\le \operatorname{tr}(M+N)/d\le1 .
$$

This proves (1). If equality holds, $F$ must be orthogonal to all remaining columns, particularly $OW^-$. Were $W^-$ nonempty, the block on rows $U^+$ and columns $U^-\cup W^-$ would have rank at least $|U^-|+1$ by its nonzero minors. Its left kernel could not contain $F$. Thus $W^-=\varnothing$ at almost every regular quadrisection of an equality map. If the angular derivative were negative somewhere, a negative crossing would persist throughout an open target interval. For a positive measure of $t$ the cut $t+\pi$ would belong to that interval, contradicting the almost-everywhere assertion. The lift of an equality map is therefore nondecreasing.

## Recovering a Blaschke product from equality

The target values with a constant interval in the angular lift form a countable set. Outside those values each of the $d$ monotone inverse sheets has a single point and is continuous in the target angle. Fix $t$ such that $t,t+\pi$ are regular, and equality holds for almost every $\theta$. Such $t$ exist by Fubini. Now the sets $U,W$ are fixed and each contains $d$ points.

At a regular equality quadrisection the blocks have rows $U,W$, columns $V,Z$, all of size $d$, and $F=U$. The trace arithmetic-geometric mean equality gives $O_{U,V}O_{U,V}^{T}=cI$ with $0<c<1$. The square block then also satisfies $O_{U,V}^{T}O_{U,V}=cI$. Orthogonality of all columns implies $O_{W,V}^{T}O_{W,V}=(1-c)I$ and therefore $O_{W,V}O_{W,V}^{T}=(1-c)I$ as well.

Work in a fixed real Cayley chart whose pole is outside $U,W$, disregarding the at most two additional values of $\theta$ that place a moving fiber at the pole. The residue weights in this chart are still positive after taking absolute values, irrespective of which of the two interlacing sets comes first. For this configuration put

$$
T(z)=\sum_{v\in V}\frac{\beta_v}{z-v}.
$$

The off-diagonal orthogonality of the block rows on $U$ gives $T(u)=T(u')$ for all $u,u'\in U$ by subtracting the two partial fractions; the factors $\sqrt{\alpha_u\alpha_{u'}}$ are nonzero. The block on $W$ gives the analogous constancy on $W$. The two constants $r_U,r_W$ are different. Otherwise the nonconstant degree-$d$ rational map $T$ would take the same value at $2d$ distinct points. Consequently

$$
\frac{T(z)-r_U}{T(z)-r_W}=c_0\frac{P_U(z)}{P_W(z)}
$$

for some nonzero constant $c_0$, since the two degree-$d$ divisors of zeros and poles are specified. At each $v\in V$ the left side equals one. Thus $V$ is a fiber of the fixed rational function $P_U/P_W$. The identical argument with columns $Z$ proves that $Z$ is also a fiber.

The zeros $U$ and poles $W$ alternate on the real projective line. Therefore every real partial fraction residue of $P_U/P_W$ has the same sign. After a possible overall change of sign the rational function maps the open upper half-plane into itself, since the imaginary part of $1/(z-w)$ is negative there. Conjugation by Cayley maps now gives a degree-$d$ finite Blaschke product $G$ on the disk. Its smooth boundary map has positive angular derivative, as follows as well from the derivative of each Blaschke factor. The fibers $U,W$ and almost every pair $V,Z$ are fibers of $G$.

It follows that $q=H\circ G$ for a continuous nondecreasing degree-one circle map $H$. To include flat intervals in this assertion, cut the source at the $d$ points of $U$. On each successive arc, the map $G$ runs once round the circle and $q$ runs once monotonically, possibly pausing. Express $q$ on each arc in the angular coordinate of $G$. The resulting $d$ nondecreasing functions have the same inverse point at almost every target angle, by the fiber conclusion. They agree everywhere: if two values differed at one coordinate, a target value strictly between them from the common full-measure set would have distinct inverse coordinates. Hence there is a single such function $H$.

For any degree-$d$ finite Blaschke product $G$, the map $(x,y)\mapsto(G(x),G(y))$ sends $dK$ to $d$ times $dK$. Here the factor $d$ denotes the integer degree. One proof uses harmonic measure. Write $\mathcal P_z(y)=(1-|z|^2)/|z-y|^2$. For $z$ in the disk, composition of a harmonic function with $G$ is harmonic. Apply the disk Poisson formula to arbitrary continuous boundary functions composed with $G$, and change variables using its $d$ boundary inverse branches, to obtain

$$
\sum_{G(y)=b}\frac{\mathcal P_z(y)}{|G'(y)|}=\mathcal P_{G(z)}(b).
$$

Both sides are continuous in $b$, so the identity holds everywhere. For $G(x)\ne b$, divide by $1-|z|^2$ and let $z$ approach $x$ radially. The boundary derivative identity $(1-|G(rx)|^2)/(1-r^2)\to |G'(x)|$ follows by differentiation, since $xG'(x)/G(x)$ is real and positive. This gives

$$
\sum_{G(y)=b}\frac{1}{|G'(y)||x-y|^2}
=\frac{|G'(x)|}{|G(x)-b|^2}.
$$

Summing this equality over $G(x)=a$ with weights $1/|G'(x)|$ proves the pushforward formula off the target diagonal. That diagonal introduces no mass: the source off-diagonal pairs with coincident images are finitely many smooth graphs, a null set for $dK$. Thus $E(H\circ G)=dE(H)$ for any circle map $H$. It remains to show that equality makes the degree-one factor $H$ Möbius. Although $H$ was constructed as a continuous map, it is $C^1$ because locally it is $q$ composed with a smooth inverse of $G$.

## Degree-one rigidity

Let $h$ denote the monotone inverse of $H$, defined at every target angle outside the countable set of plateau values. It is continuous at each such angle. At a regular target quadrisection, the four source endpoints are now single points, and (4) and (3) say their absolute cross-ratios equal the ones for the four target endpoints. This holds for almost every $t,\theta$ at equality, hence for every configuration whose four values avoid the plateau set, by continuity there. Swapping the two antipodal pairs or reversing their order gives the corresponding identities for the other cyclic labelings.

After a target rotation assume all four reference angles $0,\pi/2,\pi,3\pi/2$ avoid that exceptional set. Use the real coordinate $a=\tan(t/2)$, so the antipode is $-1/a$. Postcompose $h$ with the orientation-preserving Möbius transformation fixing its three output values at inputs $0,\infty,1$ to $0,\infty,1$. The quadruple with reference inputs $0,1,\infty,-1$ has cross-ratio $1/2$, which forces $h(-1)=-1$.

For $a>0$ with both $a,-1/a$ ordinary inverse points, write $X=h(a)>0$ and $Y=h(-1/a)<0$ in these normalized coordinates. The cross-ratio against the pair $0,\infty$ gives $X/(X-Y)=a^2/(1+a^2)$, so $Y=-X/a^2$. Against the pair $1,-1$ it gives

$$
\frac{|X-1||Y+1|}{2(X-Y)}=\frac{(a-1)^2}{2(1+a^2)}.
$$

The factors $X-1$ and $Y+1$ have the same sign by the order of these ordinary inverse points. Substitution gives $(X-1)(a^2-X)=X(a-1)^2$, which reduces to $(X-a)^2=0$. Thus $X=a$ and $Y=-1/a$ on a dense set. The original continuous $H$ agrees with the inverse Möbius transformation everywhere. This leaves no plateaus. Hence $q=H\circ G$ is a degree-$d$ Blaschke product. Conversely every such product has the stated energy by the pushforward formula.
