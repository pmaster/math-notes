# The logarithmic Lyapunov inequality for strictly convex obstacles

Peter Master with OpenAI Codex, November 28, 2026.

For every smooth strictly convex planar obstacle, the exterior Lyapunov coefficient of Burdzy, Chen and Jones is nonnegative. It vanishes exactly for ellipses, including disks. The proof uses cross-ratios of the inverse images of four normal directions on the circle. It applies when curvature vanishes at individual points, and requires no symmetry. We also compute the coefficient for [a family that includes nonconvex obstacles](LaurentFamily.md). The [full proof for every smooth simply connected obstacle](GlobalExteriorLyapunov.md) establishes both parts of Conjecture 2.5, and characterizes the minimizing circle maps in every positive degree. [BCJ, Proposition 2.4 and Conjecture 2.5](https://arxiv.org/pdf/math/0501486)

## The circle formula

Let $f$ be the conformal map from the exterior disk to the exterior of the obstacle, normalized by $f(z)=Az+O(1)$ with $A>0$. On the unit circle the squared unit normal is $q(z)=z^2 f'(z)/\overline{f'(z)}$. Pulling back the excursion law and the boundary arclength gives the measure $|dx||dy|/(\pi |x-y|^2)$. The curvature of the exterior boundary integrates to $-2\pi$. Thus the coefficient is $-2\pi+E(q)/\pi$ for the energy defined below. [Circle-coordinate derivation](../synchronous-reflection-exterior-disc/AngleMeasure.md)

## The logarithmic energy as a cross-ratio integral

Write $E(q)=\iint-\log(|q(x)+q(y)|/2)\,|dx||dy|/|x-y|^2$. Let $q:S^1\to S^1$ be a smooth, orientation-preserving covering of degree $d=1$ or $2$ with positive angular derivative. Let $F(t)=q^{-1}(e^{it})$ and $R(U,V)=\prod_{x\in U,y\in V}|x-y|$. Define

$$
A(\theta)=\frac1{2\pi}\int_0^{2\pi}\log R(F(t),F(t+\theta))\,dt,\qquad
D(\theta)=A(\theta)-d\log|1-e^{i\theta}|.
$$

For $q(z)=z^d$, $R(F(t),F(t+\theta))=|1-e^{i\theta}|^d$, by factoring the two monic polynomials. For any $q$ under consideration, $D$ is a smooth, even, periodic function. Locally label the inverse branches. Near $\theta=0$ there are exactly $d$ coincident pairs, and their chord lengths divided by $|1-e^{i\theta}|$ extend smoothly and positively through zero by the nonvanishing inverse derivatives. The other pairs stay apart.

Away from $\theta=0$, the mixed derivative in $s,t$ of $\log R(F(s),F(t))$ is the pushforward density of the circle pair kernel. For an individual pair with inverse angle coordinates $\phi,\psi$, the derivative is $\phi'(s)\psi'(t)/|e^{i\phi(s)}-e^{i\psi(t)}|^2$. Integrating the total $t$ derivative of $\partial_2\log R(F(t),F(t+\theta))$ over one period shows that this pushforward density averaged at separation $\theta$ is $-A''(\theta)$. Hence, with $L(\theta)=-\log|\cos(\theta/2)|$,

$$
E(q)-E(z^d)=-2\pi\int_0^{2\pi} L(\theta)D''(\theta)\,d\theta
=\frac{\pi}{2}\int_0^{2\pi}
 \frac{D(\pi)-D(\theta)}{\cos^2(\theta/2)}\,d\theta.
\tag{1}
$$

Both original energies are finite. The diagonal singularity of the kernel is canceled by the quadratic zero of $L$; at antipodal target pairs, the smooth density multiplies an integrable logarithm. To justify the second equality, subtract $D(\pi)$ before integrating twice by parts on either side of $\pi$. Evenness and periodicity give $D'(\pi)=0$. The boundary terms are $O(\varepsilon|\log\varepsilon|+\varepsilon)$ at $\pi\pm\varepsilon$, and those at 0 and $2\pi$ vanish since $L=L'=0$ there.

For $0<\theta<\pi$, put $U=F(t),V=F(t+\theta),W=F(t+\pi),Z=F(t+\pi+\theta)$ and

$$
P=\left(\frac{R(U,V)R(W,Z)}{R(U,W)R(V,Z)}\right)^{1/d},
\qquad
Q=\left(\frac{R(U,Z)R(V,W)}{R(U,W)R(V,Z)}\right)^{1/d},
\qquad p=\sin^2(\theta/2).
$$

Averaging over $t$ gives $\langle\log P\rangle=2[A(\theta)-A(\pi)]/d$ and $\langle\log Q\rangle=2[A(\pi-\theta)-A(\pi)]/d$. For $z^d$ these two quantities are $\log p,\log(1-p)$. Use symmetry about $\pi$ in (1) and pair $\theta$ with $\pi-\theta$ on $(0,\pi)$. This gives the exact identity

$$
E(q)-E(z^d)=\frac{\pi d}{4}\int_0^\pi
\frac{\left\langle p\log(p/P)+(1-p)\log((1-p)/Q)\right\rangle}
     {p(1-p)}\,d\theta .
\tag{2}
$$

For $d=1$, the four fibers are cyclically ordered points, and Ptolemy's identity gives $P+Q=1$. For $d=2$ we prove $P+Q\le1$ below. In either case the logarithm inequality, or weighted arithmetic-geometric mean, gives

$$
p\log(p/P)+(1-p)\log((1-p)/Q)\ \ge -\log(P+Q)\ \ge0 .
$$

Equality requires $P=p,\ Q=1-p$. The integrands are continuous at every $t,0<\theta<\pi$. Thus energy equality imposes these relations for all such configurations.

## An eight-point inequality

Suppose that $U,V,W,Z$ each consist of two circle points arranged cyclically as $u_1,v_1,w_1,z_1,u_2,v_2,w_2,z_2$. Then

$$
\sqrt{R(U,V)R(W,Z)}+\sqrt{R(U,Z)R(V,W)}
\le\sqrt{R(U,W)R(V,Z)} .
\tag{3}
$$

Equality holds precisely when all four disk hyperbolic geodesics joining the points of the respective pairs pass through a common point.

The ratios in (3) are invariant under disk Möbius transformations by the chord transformation law. The geodesics joining $U$ and $W$ cross by interlacing. Move their intersection to zero, so these two geodesics become diameters. Rotate so that $U=\{1,-1\}$, $W=\{e^{ic},-e^{ic}\}$, $0<c<\pi$. Write $V=\{e^{ib_1},-e^{ib_2}\}$, $Z=\{e^{id_1},-e^{id_2}\}$, with $0<b_i<c<d_j<\pi$.

After division by 4, the left side of (3) is

$$
\sqrt{\sin b_1\sin b_2\sin(d_1-c)\sin(d_2-c)}
+\sqrt{\sin d_1\sin d_2\sin(c-b_1)\sin(c-b_2)} .
$$

For either pairing $\sigma$ of the two $d$'s with the two $b$'s, Cauchy-Schwarz bounds this by

$$
\sin c\sqrt{\sin(d_{\sigma(1)}-b_1)\sin(d_{\sigma(2)}-b_2)}.
$$

Here one uses $\sin b\sin(d-c)+\sin d\sin(c-b)=\sin c\sin(d-b)$. Put $x=(d_1-b_1)/2,\ y=(d_2-b_2)/2,\ u=(d_1-b_2)/2,\ v=(d_2-b_1)/2$. The right side of (3), divided by 4, is $\sin c\sqrt{4\sin x\sin y\cos u\cos v}$. The identity pairing suffices if $\cos x\cos y\le\cos u\cos v$. The swapped pairing suffices if $\sin u\sin v\le\sin x\sin y$. Since $x+y=u+v$,

$$
\cos x\cos y-\cos u\cos v=\sin x\sin y-\sin u\sin v.
$$

This proves (3). Equality needs equality in both comparisons. Using the product-to-sum formula and $x+y=u+v$, this means $\{x,y\}=\{u,v\}$. Thus $b_1=b_2$ or $d_1=d_2$. If the $b$'s are equal, equality in Cauchy-Schwarz forces equal values of $\sin(d-c)/\sin d$ for $d=d_1,d_2$, a strictly increasing function on $(c,\pi)$. Thus the $d$'s are equal as well. If the $d$'s are equal, the same argument uses the strict increase of $\sin b/\sin(c-b)$ on $(0,c)$. All four geodesics are then diameters. Conversely, for four diameters the trigonometric identity above gives equality.

## Rigidity

First take $d=1$, and let $h=q^{-1}$. From equality in (2), the cross-ratio of $h(s),h(t),h(-s),h(-t)$ is the usual one for $s,t,-s,-t$, with choices of orientation or ordering immaterial if absolute chord products are used. In real Cayley coordinates $a=\tan(t/2)$ the antipode is $-1/a$. Postcompose $h$ by the orientation-preserving Möbius map normalizing the outputs at inputs $0,\infty,1$ to $0,\infty,1$. The reference points $0,1,\infty,-1$ have cross-ratio $1/2$, forcing $h(-1)=-1$.

For real $a>0$, put $X=h(a)>0,\ Y=h(-1/a)<0$. The ratio with reference pair $0,\infty$ gives $X/(X-Y)=a^2/(1+a^2)$, so $Y=-X/a^2$. The ratio with reference pair $1,-1$ gives

$$
\frac{|X-1||Y+1|}{2(X-Y)}=\frac{(a-1)^2}{2(1+a^2)} .
$$

The two factors $X-1,Y+1$ have the same sign by monotonicity and the fixed reference points. Substitution yields $(X-1)(a^2-X)=X(a-1)^2$, hence $(X-a)^2=0$. This also fixes $-1/a$. The normalized $h$ is the identity, so the original $q$ is Möbius.

For $d=2$, fix $t$. The hyperbolic geodesics for $F(t),F(t+\pi)$ meet at one point $o$. Equality in (2) implies equality in (3) at every $\theta\in(0,\pi)$, so every fiber geodesic passes through that same $o$. After precomposition of $q$ with a disk Möbius map moving zero to $o$, each fiber consists of an antipodal pair. The new covering is $H(z^2)$ for some degree-one smooth circle diffeomorphism $H$. Source Möbius transformations preserve the pair kernel, and squaring pushes it to twice itself. Therefore $E(H)=E(\mathrm{id})$; the degree-one rigidity makes $H$ Möbius. Undoing the source transformation shows that $q$ extends to a degree-two Blaschke product. Conversely a Möbius precomposition followed by squaring and a Möbius map has the baseline energy, since source Möbius transformations preserve the pair kernel and squaring sends it to twice itself. Explicitly, for disk automorphisms $M$ and $H$, the energy of $H((M(z))^2)$ is $2E(H)=2E(\mathrm{id})$. Every degree-two Blaschke product has this form: move its unique disk critical point to zero and its critical value to zero; the resulting map has a double zero there and is a rotation times $z^2$.

## Strictly convex boundaries with zero curvature at some points

The same inequality and equality classification hold when $q$ is just an orientation-preserving topological circle covering of degree one or two. This includes the squared normal of a smooth strictly convex obstacle. Its angle increases strictly because constant normal on a nontrivial boundary arc would give a line segment.

Here are the details needed when inverse branches have no angular derivatives. Let $\mu$ be the pushforward of $dK$ by the target angle difference $\arg(q(y)/q(x))$ on the punctured circle $0<s<2\pi$. It is symmetric under $s\mapsto2\pi-s$ and locally finite: target angle differences bounded away from zero require a uniformly positive separation of the source points. It has no atoms, since at fixed $x$ only finitely many $y$ realize a specified difference. The continuous function $A$ defined above satisfies

$$
 -2\pi A''=\mu\qquad (0<s<2\pi)
$$

in the sense of distributions. Indeed, smooth the increasing degree-$d$ angle lift by convolution with a periodic approximate identity and mix in a vanishing positive multiple of the linear lift $t\mapsto dt$. These smooth, positive-derivative coverings converge uniformly to $q$, and their inverse branches converge uniformly on each lifted compact angle interval by strict monotonicity. Their functions $A$ converge locally uniformly away from zero. Their pushforward measures converge against continuous test functions compactly supported away from zero, by dominated convergence off a common neighborhood of the source diagonal. The smooth identity therefore passes to the limit.

Thus $A$ is concave on the punctured angle interval. Since $\mu$ has no atom at $\pi$, the derivative exists there and is zero by symmetry. For $0<\theta<\pi$,

$$
A(\pi)-A(\theta)=\frac{1}{2\pi}\int_{(\theta,\pi)}(s-\theta)\,d\mu(s).
$$

Now $L(s)=\int_0^s(s-\theta)L''(\theta)\,d\theta$ for $0<s<\pi$, with $L''(\theta)=1/[4\cos^2(\theta/2)]$. By symmetry and Tonelli,

$$
E(q)=4\pi\int_0^\pi L''(\theta)[A(\pi)-A(\theta)]\,d\theta .
$$

This identity allows $E(q)=+\infty$. Subtracting the finite baseline and pairing $\theta,\pi-\theta$ gives (2) exactly as above. Equality again imposes $P=p,\ Q=1-p$ everywhere by continuity; the rigidity proof only used continuity and the cyclic order of the fibers.

## The exterior Lyapunov coefficient

Finally, for the normalized exterior conformal chart $f$ of a smooth strictly convex obstacle, the squared unit normal $q(z)=z^2 f'(z)/\overline{f'(z)}$ is an orientation-preserving topological covering of degree two. The normal of the positively oriented boundary turns once, and strict convexity makes its angle strictly increasing. BCJ's $\Lambda=-2\pi+E(q)/\pi$ and the disk baseline give nonnegativity. At equality, $q$ extends holomorphically to the disk, as does the boundary function $\overline{f'}$. Hence $z^2 f'(z)=q(z)\overline{f'(z)}$ has no negative Fourier modes. Integration of its exterior Laurent series yields $f(z)=Az+B+C/z$, $|C|<A$. This parametrizes an ellipse, including a disk. The converse is BCJ Proposition 2.4.
