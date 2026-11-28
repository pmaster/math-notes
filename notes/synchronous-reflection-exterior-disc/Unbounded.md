# The separation has infinite limit superior

For the disc and ellipse in the [harmonic-coordinate proof](README.md), the common quadratic-variation clock $A$ runs to infinity almost surely. Consequently $\limsup_{t\to\infty}|X_t-Y_t|=\infty$ almost surely for every fixed pair of distinct starts.

Use coordinates centered at the ellipse, and the functions $f,S,h$ from the proof. Differentiation gives
$$
S'(f(\zeta))=\frac{b-a/\zeta^2}{a-b/\zeta^2}.
$$
The fraction is an injective Möbius function of $1/\zeta^2$, since $a^2-b^2>0$. Therefore $S'(x)=S'(y)$ for exterior points implies $y=x$ or $y=-x$. The function $h$ is odd and proper, as follows from its polar formula.

Almost surely $X$ spends infinite time in each of the annuli $K_R=\{R\le |z|\le 2R\}$, for every sufficiently large integer $R$. To see this, place the whole obstacle inside the circle of radius $R/2$. From inside any larger concentric circle of radius $r$, the expected time to hit it is finite. Indeed, until first hitting it, Itô's formula gives
$$
|X_t|^2=|X_0|^2+2\int_0^t X_s\cdot dB_s+2t
       +2\int_0^t X_s\cdot n(X_s)\,dL_s .
$$
Convexity and the center inside the ellipse give $x\cdot n(x)\ge0$ on its boundary. Stopping at the circle and at a fixed deterministic time yields the expected hitting-time bound $r^2/2$. From outside the circle, ordinary planar Brownian recurrence gives almost sure return before meeting the obstacle. Thus $X$ hits $|z|=3R/2$ again after every integer time almost surely. At successive such hits separated by at least one time unit, the conditional probability of staying in $K_R$ for the next unit is at least $\mathbb P(\sup_{0\le t\le1}|B_t|<R/2)>0$. The strong Markov property and the conditional Borel–Cantelli lemma give infinite occupation. Intersect these events for the countably many integer radii.

On the event $A_\infty<\infty$, the time-change argument already gives $M_t=h(X_t)-h(Y_t)\to m\ne0$. Work on a path where the annular occupation property holds. Choose $R$ so large that $\inf_{K_R}|2h|>|m|+1$, and choose $0<\delta<\min(1,|m|)/2$. The set
$$
\{(x,y):x\in K_R,\ y\text{ in the closed exterior},\ |h(x)-h(y)-m|\le\delta\}
$$
is compact by properness. It contains neither $y=x$ nor $y=-x$. It is nonempty since $X$ visits $K_R$ at arbitrarily late times. On this set $|S'(x)-S'(y)|$ has a positive minimum. For all sufficiently late visits to $K_R$, the pair $(X_t,Y_t)$ belongs to the set. Infinite occupation makes $\int_0^\infty |S'(X_s)-S'(Y_s)|^2 ds=\infty$, a contradiction. Thus $A_\infty=\infty$ almost surely. The conformal martingale has unbounded limit superior, and the Lipschitz bound transfers this to physical separation.

## The lower limit is zero

Write $Lz=z+(b/a)\bar z$. This real-linear map is invertible since $b<a$. The formulas for $h$ and $f$ give
$$
h(f(\zeta))-L f(\zeta)=\frac{a^2-b^2}{a\bar\zeta}.
$$
It follows that $h^{-1}(w)-L^{-1}w$ tends to zero as $|w|\to\infty$ on $h(E)$, where $E$ is the closed exterior. The continuous proper injection $h$ has a continuous inverse on its closed image. This inverse is uniformly continuous: for two sequences of image points whose mutual distances tend to zero, any bounded subsequence has a convergent subsequence on which the inverse differences tend to zero. Along subsequences going to infinity, the displayed estimate and the linearity of $L^{-1}$ give the same conclusion.

Almost surely the time-changed planar Brownian motion $M_t=h(X_t)-h(Y_t)$ comes arbitrarily close to zero at arbitrarily late times, by recurrence and the divergence of its continuous clock. Uniform continuity of $h^{-1}$ then gives $\liminf_{t\to\infty}|X_t-Y_t|=0$.
