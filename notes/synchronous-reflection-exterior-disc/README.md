# Synchronous reflected Brownian motions outside a disc

Peter Master with OpenAI Codex, November 28, 2026. [Archived version 1.0](https://doi.org/10.5281/zenodo.24630278)

For every fixed pair of distinct starting points in the closed exterior of a disc, the distance between the synchronously reflected particles has strictly positive limit superior almost surely. This answers Problem 5(ii) on Burdzy's list affirmatively and Problem 2.6 of Burdzy, Chen and Jones negatively. The same conclusion holds for the exterior of every nondegenerate ellipse. [Burdzy, Problem 5(ii)](https://sites.math.washington.edu/~burdzy/open.pdf) · [Burdzy, Chen and Jones, Problem 2.6](https://arxiv.org/abs/math/0501486)

In fact the separation has infinite limit superior and zero limit inferior almost surely for every such pair of starts. [Proof of both limits](Unbounded.md)

A companion note gives a direct derivation of Virág’s vanishing excursion coefficient for ellipses and characterizes ellipses by a squared-sine integral. [The excursion angle measure](AngleMeasure.md)

## A conformal martingale observation

Let $M$ be a continuous complex local martingale starting at a deterministic $m\ne0$. Suppose its real and imaginary parts have the same quadratic variation $A_t$ and zero cross-variation. Then
$$
\mathbb P\!\left(\limsup_{t\to\infty}|M_t|>0\right)=1.
$$
Indeed, the time-change theorem for conformal local martingales gives $M_t=m+W_{A_t}$ with $W$ standard planar Brownian motion. One may enlarge the probability space to continue the Brownian motion past a finite terminal clock. Almost surely, the path of $W$ never visits the fixed point $-m$ at any finite time and its range is unbounded. On $A_\infty<\infty$, continuity gives $M_t\to m+W_{A_\infty}\ne0$. On $A_\infty=\infty$, continuity of the clock and $A_0=0$ give $\limsup |M_t|=\infty$. This argument applies also to clocks with flat intervals. [Pitman and Yor, sections on time changes and planar Brownian motion](https://www.stat.berkeley.edu/~aldous/205B/pitman_yor_guide_bm.pdf)

There is also a proof of positive limit superior that avoids the time change. Fix $0<\varepsilon<|m|<R$, and stop $M$ on its first exit from the annulus $\varepsilon<|z|<R$. The harmonic function $\log(R/|z|)$ of the stopped process is a bounded martingale by Itô's formula. Up to time $t$ its expectation is $\log(R/|m|)$. On paths that exit at the inner circle by $t$ its value is $\log(R/\varepsilon)$, and it is nonnegative on all other paths. Letting $t$ increase gives
$$
\mathbb P(\text{hit }\varepsilon\text{ before }R)
\le \frac{\log(R/|m|)}{\log(R/\varepsilon)} .
$$
A continuous path tending to zero stays strictly inside some integer radius $R>|m|$ for all time and hits every smaller inner circle. For each such $R$ the displayed bound tends to zero as $\varepsilon\downarrow0$. Taking the countable union over $R$ gives the claim.

## The disc

Translation and Brownian scaling reduce the question to the closed exterior $E=\{z\in\mathbb C: |z|\ge1\}$. In the usual Skorokhod representation, both particles have the same standard planar Brownian driver $B$. Their finite-variation terms are in the radial direction and are supported on the unit circle. In these smooth exterior domains, pathwise uniqueness for the Skorokhod problem makes each particle a nonanticipative function of its starting point and the common driver, so both are adapted to the driver’s filtration. [Lions and Sznitman (1984)](https://doi.org/10.1002/cpa.3160370408)

Define
$$
h(z)=z+\frac1{\bar z}.
$$
In polar coordinates $h(re^{i\theta})=(r+r^{-1})e^{i\theta}$. The radius $r+r^{-1}$ is strictly increasing on $[1,\infty)$, so $h$ is injective there. Its radial derivative vanishes at $r=1$. For $z,w\in E$,
$$
|h(z)-h(w)|\le |z-w|+\frac{|z-w|}{|z|\,|w|}\le 2|z-w|.
$$

Both coordinates of $h$ are harmonic on $\mathbb C\setminus\{0\}$. Applying Itô's formula to $h(X)$ and $h(Y)$, the Laplacian terms vanish by harmonicity and the local-time terms vanish by the boundary derivative calculation. The synchronous $dB$ terms from the identity part cancel. Thus for $M=h(X)-h(Y)$,
$$
dM_t=\left(\frac1{\bar Y_t^{\,2}}-\frac1{\bar X_t^{\,2}}\right)d\bar B_t .
$$
Complex multiplication followed by conjugation is a similarity, allowing a zero coefficient. Consequently the two real components of $M$ have zero cross-variation and common clock
$$
A_t=\int_0^t\left|Y_s^{-2}-X_s^{-2}\right|^2\,ds.
$$
Injectivity gives $M_0\ne0$, including when either particle starts on the boundary. The martingale observation and $|X_t-Y_t|\ge |M_t|/2$ prove the assertion.

## Ellipses

Up to translation and rotation an ellipse with positive semiaxes $a+b,a-b$ has $a>b\ge0$. Its closed exterior is parametrized by
$$
z=f(\zeta)=a\zeta+b/\zeta,\qquad |\zeta|\ge1 .
$$
The circle $|\zeta|=r$ maps to the ellipse with semiaxes $ar+b/r,ar-b/r$. Both semiaxes strictly increase for $r\ge1$, and these nested ellipses fill the exterior. The difference formula
$$
f(\zeta)-f(\eta)=(\zeta-\eta)(a-b/(\zeta\eta))
$$
shows $|f(\zeta)-f(\eta)|\ge(a-b)|\zeta-\eta|$. Also $f'\ne0$ on a neighborhood of the closed exterior. Define the holomorphic function $S$ there by $S(f(\zeta))=a/\zeta+b\zeta$, and set $h(z)=z+\overline{S(z)}$.

For $\zeta=re^{i\theta}$,
$$
h(f(\zeta))=(r+r^{-1})(ae^{i\theta}+be^{-i\theta}).
$$
The real-linear map $u\mapsto au+b\bar u$ is invertible because $a>b$. Applied to the radial disc map above, it proves that $h$ is injective and Lipschitz with constant at most $2(a+b)/(a-b)$. The displayed radial derivative vanishes at $r=1$. Since $f$ is conformal with nonzero derivative there, the image of the radial direction is the normal to the ellipse. Hence $\partial_n h=0$ on its boundary.

Itô's formula now gives
$$
d[ h(X_t)-h(Y_t) ]=\overline{S'(X_t)-S'(Y_t)}\,d\bar B_t .
$$
The same martingale observation and Lipschitz bound prove the almost sure assertion for the ellipse.

Cranston and Le Jan proved that the exterior-disc particles never meet at finite time. Their exterior theorem leaves the long-time separation open. Burdzy, Chen and Jones computed a vanishing Lyapunov coefficient for the exteriors of discs and ellipses and explicitly posed the disc convergence question. [Cranston and Le Jan, section 2](https://www.numdam.org/item/AIHPB_1989__25_2_99_0/) · [Burdzy, Chen and Jones, section 2](https://arxiv.org/abs/math/0501486)

Lean verifies the unit-disc coordinate’s harmonicity, injectivity, distance bound, normal derivative and covariance calculation, together with deterministic consequences of a continuous nondecreasing clock. Two further lemmas derive almost sure late separation from annular probability bounds, and arbitrarily late large Brownian excursions from the one-time Gaussian laws. The applications of Itô’s formula, the conformal martingale time change and the infinite-occupation argument are given in the written proofs. [Disc coordinate and time change](ExteriorCore.lean) · [Annular bound](AnnularSeparation.lean) · [Brownian excursions](BrownianExcursions.lean)
