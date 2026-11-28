# A rectifiable curve through the intersection of two Brownian frontiers

Peter Master, with OpenAI Codex · 28 November 2026. [Archived version 1.0](https://doi.org/10.5281/zenodo.24629946)

Let $W:[0,1]\to\mathbb C$ be planar Brownian motion and let $K=W[0,1]$. Almost surely, for every two distinct complementary components $U,V$ of $K$, the set
$$
E=\partial U\cap\partial V
$$
is contained in a rectifiable curve. In fact, when $E$ is nonempty it has upper box dimension at most $3/4$. This answers Question 18 in Christopher Bishop's 2021 research statement. The containing curve may leave the Brownian trace. Bishop's earlier proposal connects these intersections to Brownian cut points. We show that a finite collection of Brownian path segments suffices for each pair of components. [Bishop, Question 18](https://www.math.stonybrook.edu/~bishop/vita/research_F21.pdf) · [Earlier discussion of crossing sets, p. 10](https://www.math.stonybrook.edu/~bishop/vita/nsf15.pdf)

## Brownian facts used in the proof

1. Almost surely Brownian motion surrounds its starting point by loops arbitrarily soon. For example, start at the origin and follow the polygonal route through $(3,0),(3,3),(-3,3),(-3,-3),(2,-3),(2,1)$. In a small square about $(2,0)$ the first and last segments cross. Every path in a sufficiently thin uniform tube makes both crossings and has a closed subpath of winding one about the origin. Brownian motion has positive probability to follow that tube. Scaling gives a positive lower bound, independent of $n$, for having a surrounding loop before time $1/n$. The events decrease, so their intersection has positive probability and hence probability one by the germ zero-one law. Continuity makes the loops arbitrarily small. A complementary component accumulating at the starting point would contain a point outside one such loop and points inside it, which contradicts connectedness. We call a point on no complementary boundary *buried*. The strong Markov property gives burial at a stopping time strictly before 1. [Burdzy, Problem 2(ii)](https://sites.math.washington.edu/~burdzy/open_mathjax.php)

2. No point on the boundary of a complementary component of $K$ has three visits. [Burdzy and Werner, Theorem 1](https://doi.org/10.1214/aop/1042644710)

3. For Brownian motion on a fixed nondegenerate interval $I$, let $C_I$ be the set of points $W_t$ with disjoint traces strictly before and strictly after $t$ within $I$. This cut-point set has box dimension $3/4$ almost surely. For the unit interval, Holden, Lawler, Li and Sun recall the box-dimension theorem and the planar intersection exponent $5/4$, giving $2-5/4=3/4$. Translation and Brownian scaling give the same bound on any fixed interval. [Holden, Lawler, Li and Sun, pp. 1–2](https://arxiv.org/pdf/1803.10613)

We use Fact 3 simultaneously for all rational intervals. We also use Fact 1 at all rational times less than 1 and at the following countable collection of stopping times. For closed intervals $I,J$ with rational endpoints, $\max I<\min J$, let $T_{I,J}$ be the first time at or after $\min J$ when $W$ hits $W(I)$. On $T_{I,J}<1$, its position is buried in $K$. The earlier trace $W(I)$ is known by time $\min J$, so its first hit is a stopping time. All these statements hold on one event of probability one.

## A separating loop based away from the frontiers

Fix a path in this event and choose $u\in U$, $v\in V$. The plane curve $K$, as a continuous image of the interval, is a Peano continuum. It contains a Jordan curve separating $u$ from $v$, by the planar Peano separation theorem. Passing to the sphere does not change this separation, since a compact plane set has only one unbounded complementary component. [Planar separation theorem, Lemma 7.2](https://msp.org/gt/2018/22-1/gt-v22-n1-p12-p.pdf)

Let $F(z)=(z-u)/(z-v)$ and take a continuous lift $\theta(t)$ of the argument of $F(W_t)$. There are times $s<t$ with $W_s=W_t$ and $\theta(t)-\theta(s)$ a nonzero multiple of $2\pi$. Otherwise $\theta$ would descend to a continuous real-valued argument on all of $K$, since a continuous surjection from a compact space to a Hausdorff space is a quotient map. Its restriction to the separating Jordan curve would be a continuous argument there. This contradicts the nonzero difference of the winding numbers of that curve about $u$ and $v$.

Almost surely neither endpoint $W_0,W_1$ is revisited, by polarity of points for planar Brownian motion and reversal of increments. Thus $0<s<t<1$. Choose disjoint rational closed time windows $I,J\subset(0,1)$, in chronological order, containing $s,t$ in their interiors, so short that the lift on each differs from its value at the selected time by less than $\pi/3$. Set $b=T_{I,J}$. Then $b\in J$, and $W_b=W_a$ for some $a\in I$. The difference $\theta(b)-\theta(a)$ is an integer multiple of $2\pi$ within $2\pi/3$ of $\theta(t)-\theta(s)$, hence equals it. The chronological loop $W[a,b]$ has different winding numbers about $u,v$, and its base point $w=W_b$ is buried. The countable stopping-time formulation above is what permits the windows to be chosen after seeing the path.

Every loop in $K$ with different winding numbers about $u,v$ contains $E$. Indeed, if its compact image missed $z\in E$, winding number would be constant on a neighborhood of $z$. That neighborhood meets both $U$ and $V$, and winding number is constant throughout each of them.

## Covering the common frontier by cut-point sets

Subdivide $[a,b]$ at finitely many rational interior times so that each resulting segment lies in an open disk whose closure misses both $u$ and $v$. This is possible by uniform continuity and the positive distance from $K$ to $\{u,v\}$. All junctions of this loop lie outside the compact set $E$, including the base point. Extend the first segment a little to the left and the last a little to the right to obtain intervals with rational endpoints. Make the extensions small enough that each stays in its segment's disk and avoids $E$. If needed, insert another rational subdivision point first so the first and last segments are distinct. Write $L_1,\ldots,L_m$ for the resulting rational intervals. Their endpoint positions lie outside $E$.

Fix $z\in E$. If the ends of every $W(L_j)$ could be joined by a path in $W(L_j)\setminus\{z\}$, then we could join the original junctions by paths there too, using the short extensions in reverse where necessary. Concatenation would give a loop missing $z$, still lying in $K$. Each replacement takes place in a disk that avoids $u,v$ and has the same junctions as the original segment. The two loops therefore have the same winding numbers about $u,v$. This contradicts the preceding paragraph. For at least one $L_j$, the two ends cannot be joined in $W(L_j)\setminus\{z\}$.

Here is the elementary reason this makes $z$ a Brownian cut point of $L_j$. The trace visits $z$ at most twice by Fact 2, and neither endpoint is $z$. With one visit, the portions before and after it are disjoint, since an intersection would join the two ends by following the original path on either side. With two visits, let $A,B,C$ be the images of the time intervals before the first visit, between the visits, and after the second visit, omitting the visit times. These are path-connected sets avoiding $z$. We have $A\cap C=\varnothing$. If both $A\cap B$ and $B\cap C$ were nonempty, the two ends could be joined. If $A\cap B=\varnothing$, the first visit is a cut time. If $B\cap C=\varnothing$, the second visit is a cut time. The other occurrence of $z$ causes no intersection with the portion containing no occurrence.

Consequently $E\subseteq C_{L_1}\cup\cdots\cup C_{L_m}$. Fact 3 and finite stability of upper box dimension give $\overline{\dim}_{\rm B} E\le3/4$.

## From box covers to a finite-length curve

For any fixed $s\in(3/4,1)$, at scale $2^{-n}$ at most $O(2^{ns})$ dyadic squares meet $E$. In a large root square containing $E$, take the centers of the occupied squares and join each to its parent center. The total length is $O(\sum_n 2^{-n(1-s)})<\infty$. Traverse each finite subtree once in each direction, starting at the root, and parametrize at speed at most one on a common bounded interval, waiting at the root after completion. A uniformly convergent subsequence exists by Arzelà–Ascoli. Every occupied center belongs to the limiting image, since all sufficiently deep tours visit it and their visit times have convergent subsequences. Every point of $E$ is a limit of occupied centers. The limiting Lipschitz curve therefore contains $E$. The same probability-one event applies to every pair of components.

Lean verifies that if a point separates the endpoints of a continuous path within its trace and is visited once or twice in the interior, then one of its visits is a cut time. [Formal lemma](CutAtTwoVisits.lean)
