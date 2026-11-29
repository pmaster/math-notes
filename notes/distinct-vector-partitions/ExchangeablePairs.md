# An elementary finite-deletion proof using exchangeable pairs

Peter Master, with OpenAI Codex assistance, 29 November 2026

Choose uniformly among all sets of distinct nonzero vectors of nonnegative integers whose sum is $(n,n)$. For every fixed finite set $F$ of such vectors, their inclusion indicators converge jointly to independent fair bits. In particular the probability of avoiding $(1,0)$ and $(0,1)$ tends to $1/4$. The proof below uses finite product measures, Chebyshev's inequality and exponential concentration for independent bounded variables. [OEIS A398329](https://oeis.org/A398329) · [Unrestricted count A219554](https://oeis.org/A219554)

### A lower bound on the probability of the prescribed sum

Use the finite set $U_n=\{0,\ldots,n\}^2\setminus\{(0,0)\}$. With $|v|=v_1+v_2$ and $t>0$, include each $v$ independently with probability $p_v=(1+e^{t|v|})^{-1}$. A set $S$ has probability proportional to $\exp(-t\sum_{v\in S}|v|)$, so conditioning on total vector $(n,n)$ gives the desired uniform measure. Call that event $E$.

Set $\delta=\lfloor n^{3/4}\rfloor$, $T=\lfloor\delta/4\rfloor$. Choose $t$ so the expected first coordinate of the total over $|v|\le T$ is $n-\delta$. By symmetry the expected second coordinate is the same. The truncated mean is continuous and strictly decreasing. At zero it is of order $T^3$, and at infinity it vanishes, giving a unique $t$ for all sufficiently large $n$.

We need only $t\asymp n^{-1/3}$. Indeed, for a trial value $s=c n^{-1/3}$ with fixed $c>0$, the mean equals

$$\frac12\sum_{k=1}^T\frac{k(k+1)}{1+e^{sk}}.$$

Its upper bound is at most $C s^{-3}$ by summing $k(k+1)e^{-sk}$. Its lower bound is at least $c_0 s^{-3}$ by summing over $1/s\le k\le 2/s$, which is contained in $[1,T]$ for large $n$. Both bounds have absolute constants. Choosing first a small, then a large trial constant brackets the required $t$.

For either coordinate the variance of the truncated sum is at most $\sum_{k\ge1}(k+1)k^2e^{-tk}=O(t^{-4})$. These power-sum bounds follow, for example, by differentiating the geometric series. Chebyshev's inequality shows that with probability $1-o(1)$ both coordinates are within $\delta/2$ of their means. The probability of including any point of weight greater than $T$ is at most $(n+1)^2e^{-tT}=o(1)$. Thus with probability $1-o(1)$ the sample contains only points of weight at most $T$ and its missing vector $v=(n,n)-\sum_{w\in S}w$ has both coordinates between $\delta/2$ and $3\delta/2$.

Append $v$. It belongs to $U_n$ and is the unique point of the resulting set of weight greater than $T$. The map is injective and its image lies in $E$. The probability of $S\cup\{v\}$ is exactly $e^{-t|v|}$ times that of $S$. It follows that

$$\Pr_t(E)\ \geq\ (1-o(1))e^{-3t\delta}\ \geq\ e^{-C n^{5/12}}.$$

### Exchangeable copies of each inclusion decision

Write $F=\{v_1,\ldots,v_d\}$ with $d$ fixed; the case $d=0$ is immediate. Set $L=\lfloor 1/t\rfloor$. For each $v_j$, select $\asymp_F L^2$ disjoint pairs of allowed points $(u,u+v_j)$, at distances of order $L$ from the origin. The pairs for different $j$ must also be disjoint and avoid $F$. One explicit placement uses $u\in m\mathbb Z^2$ inside $[3jL,(3j+1)L)\times[L,2L)$, with $m>2\max_{v\in F}|v|$. For large $n$ these boxes and their translates lie inside $U_n$. Within each box the lower and upper endpoints fall in different residue classes modulo $m$, and different boxes are separated by more than any fixed displacement.

The endpoint inclusion probabilities lie in a fixed compact subinterval of $(0,1)$ depending only on $F$. Let $J_j$ count pairs in family $j$ with exactly one endpoint selected. The single-occupancy indicators are independent and have probabilities bounded below. Hoeffding's inequality gives constants $a,b>0$ with $\Pr_t(J_j<a L^2)\le e^{-bL^2}$. Given the occupancy count (zero, one or two) of each pair, the indicators that the upper endpoint is selected in singly occupied pairs are independent. Their common odds are $e^{-t|v_j|}$, the same as for the untouched indicator of $v_j$. Include that indicator as one further trial. Its success and all the upper-endpoint successes have sum $K_j$ out of $J_j+1$ trials.

For any fixed $\epsilon>0$, the success parameter tends to $1/2$. Conditional Hoeffding, the preceding bound for $J_j$ and a union bound over the fixed $d$ give

$$\Pr_t\left(\max_j\left|\frac{K_j}{J_j+1}-\frac12\right|>\epsilon\right)
   \le C_{F,\epsilon}e^{-b_{F,\epsilon}L^2}.$$

Since $L^2\asymp n^{2/3}$, the same bad event has probability $o(1)$ conditional on $E$, by the lower bound for $\Pr_t(E)$.

Finally reveal the selected points outside the pairs and $F$, the occupancy counts of all pairs, and all $K_j$. This information determines the total: replacing a lower endpoint by its upper endpoint, or selecting $v_j$ itself, adds the same vector $v_j$. Within each family the $K_j$ successes are uniformly distributed over the $J_j+1$ trials, independently across families. Conditioning additionally on $E$ therefore preserves these conditional laws on every class compatible with $E$. Given the revealed information the inclusion probability for $v_j$ is exactly $K_j/(J_j+1)$. Every prescribed bit pattern has conditional probability given by the corresponding product of these fractions and their complements. Each factor converges in probability to $1/2$ under $E$ and is bounded by one, so the expected product tends to $2^{-d}$.
