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

## Formal proof for the exterior of a disc

For every fixed pair of distinct starts, almost surely there is an ε > 0 such that the particles are at least ε apart at arbitrarily late times. The proof begins with two independent real Brownian coordinates and the two reflection equations. It applies to every disc center and positive radius. The file compiles with Lean and Mathlib v4.33.1. [Complete proof, theorem `ExteriorDisc.separation_ae`](Nonconvergence.lean)

The estimate at the heart of the proof controls the probability that the particles come very close before their transformed separation leaves a fixed annulus. A circle-mean identity gives a bound on each increment of a clipped logarithm. Summing the errors over a uniform mesh and taking its limit gives a bound independent of the time horizon.

The written arguments also establish that the limit inferior is zero and the limit superior is infinite for discs and ellipses. The separate files verify the harmonic coordinate, a general annular separation criterion, and Brownian excursions. [Disc coordinate](ExteriorCore.lean) · [Annular separation](AnnularSeparation.lean) · [Brownian excursions](BrownianExcursions.lean)
