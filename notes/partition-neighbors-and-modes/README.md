# Equal neighbors and the most frequent part in integer partitions

Peter Master with OpenAI Codex, November 28, 2026.

Václav Kotěšovec posed two questions on November 20, 2026. One compares the number of repeated adjacent parts with the number of distinct sizes. The other compares two ways a small part can be the most frequent. Write $p(n)$ for the number of ordinary partitions and put $\alpha=\pi/\sqrt6$. [A360254](https://oeis.org/A360254) · [A364193](https://oeis.org/A364193) · [A241131](https://oeis.org/A241131)

## Equal neighbors

Write $L$ for the length of a partition in decreasing order and $D$ for its number of distinct part sizes. Each block of $r$ equal entries contributes $r-1$ equal adjacent pairs. Consequently A360254 counts $L>2D$. Since $D(D+1)/2\le n$, every exception has $L\le 2\sqrt{2n}<3\sqrt n$. Conjugating its Ferrers diagram produces a partition whose largest part is at most $3\sqrt n$.

Here is an exponential bound on the number $E(n)$ of exceptions. Put $t=\alpha/\sqrt n$ and $f(u)=-\log(1-e^{-u})$. Coefficient positivity gives

$$
\log E(n)\le nt+\sum_{j\le3\sqrt n} f(tj).
$$

Use the bound when $E(n)>0$. The function $f$ decreases, so its sum over all positive $j$ is at most $t^{-1}\int_0^\infty f(u)\,du=\pi^2/(6t)$. The integral follows by integrating the positive power series for the logarithm. The omitted interval $3\sqrt n<j\le4\sqrt n$ contains at least $\sqrt n-1$ integers and each contributes at least $\delta=f(4\alpha)>0$. Hence

$$
E(n)\le \exp\big((2\alpha-\delta)\sqrt n+\delta\big).
$$

The Hardy–Ramanujan asymptotic $p(n)\sim e^{2\alpha\sqrt n}/(4\sqrt3\,n)$ now gives $E(n)/p(n)=O(n e^{-\delta\sqrt n})$. This proves A360254 is asymptotic to $p(n)$. [Hardy and Ramanujan (1918)](https://doi.org/10.1112/plms/s2-17.1.75)

## The least part as unique mode

Choose a partition of $n$ uniformly and let $M_j$ count its parts equal to $j$. Write $A(n)$ for the number whose least part is the unique most frequent size, and $B(n)$ for the number where size one attains the maximum, ties allowed. We prove $A(n)\sim B(n)$.

Removing specified copies of each size gives, for any finite index set $I$ and nonnegative integer thresholds,

$$
\Pr(M_j\ge k_j\text{ for every }j\in I)=p(n-\sum_{j\in I}jk_j)/p(n),
$$

where $p(m)=0$ for $m<0$. Hardy–Ramanujan gives $p(n-\lfloor y\sqrt n\rfloor)/p(n)\to e^{-\alpha y}$ for fixed $y\ge0$, also when the shift changes by a bounded amount. The joint survival functions therefore show that $(M_j/\sqrt n)_{j\in I}$ converges to independent exponentials of respective rates $\alpha j$.

We need uniform control of large $j$. For absolute $C,c>0$ and $0\le m\le n$,

$$
p(n-m)/p(n)\le C e^{-c m/\sqrt n}.
$$

For $m\le n/2$ this follows from the two-sided Hardy–Ramanujan bounds, $n/(n-m)\le2$, and $\sqrt n-\sqrt{n-m}\ge m/(2\sqrt n)$. For $m>n/2$, monotonicity bounds the ratio by $p(\lceil n/2\rceil)/p(n)$, which is $O(e^{-c\sqrt n})$ for any sufficiently small positive $c$. Enlarging $C$ covers the small indices. Thus for every $\varepsilon>0$ the chance that any $j>J$ has $M_j\ge\varepsilon\sqrt n$ is at most $C\sum_{j>J}e^{-c\varepsilon j}$.

The probability that size one ties for the maximum tends to zero. Its limsup is bounded by the probability in the limit that $M_1/\sqrt n\le\varepsilon$, plus the large-$j$ tail just estimated, plus the limsup of a tie with some $2\le j\le J$. The last term is zero because each limiting pair has a continuous joint density and the diagonal is closed. First take $J\to\infty$, then $\varepsilon\downarrow0$. The chance of having no ones at all also tends to zero, by the removal identity with $k_1=1$.

Finally $B(n)/p(n)$ stays bounded away from zero. For fixed $T>0$, require $M_1\ge\lceil T\sqrt n\rceil$ and every other multiplicity below that threshold. The union bound and the removal identity give a limiting lower bound of $e^{-\alpha T}-\sum_{j\ge2}e^{-\alpha jT}$. The uniform tail bound justifies passing to the infinite sum. Choose $T$ so $e^{-\alpha T}<1/2$ and this difference is positive.

The two classes differ only on partitions with no ones or a tie for the maximum involving size one. Their symmetric difference is $o(p(n))$, while $B(n)$ is bounded below by a positive multiple of $p(n)$. This proves the claimed equivalence.
