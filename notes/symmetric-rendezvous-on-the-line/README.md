# Approximating symmetric rendezvous on the line

Peter Master with OpenAI Codex, November 28, 2026.

Two players start two units apart on a line. They have no common orientation, move at speed at most one, use the same strategy, and randomize independently. Let $R$ be the infimum of their expected first meeting time. We prove three estimates for this game.

* Optimizing the mean truncated at $m$ gives a lower bound within $20/(m+4)$ of $R$.
* An optimal grid strategy has meeting-time tail $O(m^{-2})$. The best independent repeated blocks of length $n$ approximate $R$ to within $O(1/n)$, through both even and odd block lengths.
* An explicit 24-step policy gives $R\le 6073201717256563/1427981319870299=4.252998013873306\ldots$.

Han, Du, Vera and Zuluaga conjectured that the unrestricted value and the limiting value of their $n$-Markovian strategies both equal $4.25$. Our convergence result identifies the two values. Their numerical value remains open. [Original research article](https://doi.org/10.1287/opre.1070.0439) · [Authors' accessible version, §§2–4](https://pure.uvt.nl/ws/files/1303232/improved_bounds.pdf)

## Finite horizons and the optimal tail

By the grid reduction of Han et al., it suffices to consider paths which move one unit left or right at each integer step and interpolate linearly. Write $T$ for the first meeting time. Starting at distance two, a first meeting occurs at an integer time, since both displacements have the same parity at each integer time and their relative velocity has magnitude at most two. Put

$$
p_m=\Pr(T>m),\qquad a_m=\mathbb E[\min(T,m)].
$$

Let $L_m$ be the minimum of $a_m$ over all symmetric grid laws. It is a finite optimization over the common probability distribution on words of length $m$. The players draw independently and their local coordinate frames have independent fair orientations. The objective is a quadratic polynomial on this finite simplex.

First observe that $R\le5$. For each three-step block, independently choose a fair direction, walk one step in that direction, then walk two steps in the opposite direction. When physical directions differ, meeting occurs at step one or three with equal probabilities. When they agree, the players finish at their original separation. The mean $C$ therefore satisfies $C=(1+3)/4+(3+C)/2$, so $C=5$.

From any law through time $m$, construct a full strategy by executing that law, retracing its steps for the next $m$ steps, and then using the strategy of mean five from home. Each player can implement this without learning anything about the other. Braun and Wierman used retracing and restarting to compute finite upper bounds. Here a single cutoff controls the discrepancy from the unrestricted optimum. [Braun and Wierman, p. 255, equation (2)](https://combinatorialpress.com/article/cn/Volume%20234/vol-234-paper%2017.pdf)

The constructed strategy gives $R\le a_m+(m+5)p_m$. Since $a_{m+1}=a_m+p_m$, every law specified through step $m+1$ satisfies

$$
R-a_{m+1}\le \frac{m+4}{m+5}(R-a_m).
$$

Iterating from $a_0=0$ and then taking the minimum over laws yields

$$
0\le R-L_m\le \frac{4R}{m+4}\le\frac{20}{m+4}.
$$

The truncated optimum also gives an upper bound directly. Use a continuation of mean at most $R+\varepsilon$ after retracing and let $\varepsilon$ decrease to zero. The preceding recurrence now reads $(m+R)(R-a_{m+1})\le(m+R-1)(R-a_m)$. These factors are nonnegative since unit speed gives $R\ge1$. Induction gives $(m+R-1)(R-L_m)\le R(R-1)$. Rearranging yields the computable bracket

$$
L_m\le R\le\frac{(m-1)L_m}{m-L_m}\qquad(m>L_m).
$$

There is an optimal infinite grid law. The space of infinite sign sequences is compact and metrizable, so its space of probability laws is weakly compact. Each $a_m$ depends continuously on finitely many cylinder probabilities. Consequently $\mathbb E T=\sup_m a_m$ is lower semicontinuous and attains its minimum. This argument also applies if fair reflection is incorporated by requiring the law to be invariant under negation, a closed condition.

For an optimal law, $R-a_k=\mathbb E[(T-k)_+]$. Taking $k=\lfloor m/2\rfloor$ gives, for $m\ge1$,

$$
(m-k)p_m\le R-a_k\le \frac{20}{k+4},
\qquad p_m\le \frac{80}{m^2}.
$$

The tail bound holds for every optimal grid law. The accompanying [Lean file](Cutoff.lean) checks the cutoff inequality, the tail estimate and the intrinsic upper bound from their stated recurrence and residual-mean hypotheses.

## Independent blocks of every sufficiently large length

Write $R_n$ for the infimum in the $n$-Markovian class of Han et al. Each player independently repeats a common law on $n$-step generators, with fresh private random choices and a fair direction for each block. The first step can always be normalized as forward. A block is distance-preserving when every surviving pair finishes two units apart. [Definition and renewal formula in §§2.2 and 3.1](https://pure.uvt.nl/ws/files/1303232/improved_bounds.pdf)

For even $n=2m$, let both players follow an optimal grid law for $m$ steps and retrace. At the end they are back home. The probability $q$ of surviving this block is at most $p_m$, and the expected time spent in the block is at most $a_m+mp_m$. Fresh copies restart the same game. For $m^2>80$ this yields

$$
0\le R_{2m}-R\le \frac{(m+R)p_m}{1-p_m}
\le\frac{80(m+5)}{m^2-80}.
$$

For odd $n=2m+3$, append the three-step rule above to the same retraced prefix. If the physical directions of the appended rules differ, the players meet during those three steps. If the directions agree, both players have the same displacement from home. Thus any surviving pair still has separation two. A fresh fair reflection in the next block makes the law independent of the players' locations and orientations at the end of this block. Its cost is at most $a_m+(m+3)p_m$, and its survival probability is at most $p_m$. Therefore

$$
0\le R_{2m+3}-R\le \frac{80(m+8)}{m^2-80}.
$$

This proves $R_n=R+O(1/n)$ for the complete sequence.

## The 24-step policy

Han et al. reported a 15-step bound of $4.2574$. In November 2026 Lawrence Rowland posted a 24-step return-home policy with mean $8502716049883161287/1999178267027596331=4.253105483447\ldots$. Our certificate gives a slightly smaller mean at the same block length. [Han et al.](https://doi.org/10.1287/opre.1070.0439) · [Rowland's policy and verification](https://github.com/lawrencerowland/open-math-agents/pull/2)

The [policy table](policy.tsv) lists 2,487 words with positive integer weights totaling 99,999,987. Read each six-digit hexadecimal word from the most significant bit, moving right on a one and left on a zero. In every block each player draws a word in proportion to its weight and reflects it with a fresh independent fair coin. Each word has twelve ones, so every path returns home after 24 steps. Infinite independent draws on this finite alphabet give a probability law on continuous unit-speed paths. A finite time interval depends on only finitely many draws, so the map to paths is continuous in the topology of uniform convergence on compact intervals.

Let $S_t$ be the integer mass of ordered pairs of signed words that have survived step $t$, where $S_0$ is the total pair mass. For a player starting on the left with displacement $x_s$ and a player on the right with displacement $y_s$, survival through $t$ is equivalent to $x_s\le y_s$ at every integer $s\le t$. The expected time in one block is $\sum_{t=0}^{23}S_t/S_0$. The block restarts with probability $S_{24}/S_0$. Summing the geometric series gives the stated fraction.

Run [verify.py](verify.py) with Python 3.10 or later. It checks the table, counts surviving pairs with integer arithmetic, reproduces the exact fraction, and compares it with Rowland's fraction.
