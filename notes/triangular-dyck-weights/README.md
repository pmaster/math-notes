# Two weights in the triangular Dyck-path algorithm

Peter Master with OpenAI Codex, November 28, 2026.

Mikhail Kurkov proposed three identities for the Dyck-path array A140717. We give a path interpretation of his triangular update which proves them together. The first update identity already has a public all-size proof argument in an October 2026 preregistration. That argument expressly leaves out the doubled-exponent update and the antidiagonal continued fraction. We derive these two companion results below. [A140717](https://oeis.org/A140717) · [Kurkov's MathOverflow question](https://mathoverflow.net/questions/477465/elegant-algorithm-for-a140717) · [Earlier argument for the first update](https://github.com/the-omega-institute/trureturing/issues/24510)

Use a Dyck path of semilength $n$ drawn with east and south steps, initially at $(0,0)$ and ending at $(n,n)$ in coordinates $(x,y)$, with $x\ge y$. East corresponds to the usual up-step. Let $v$ be the number of valleys (south followed by east), and let $H$ be their sum of heights $x-y$. For $n>0$ the path has $v+1$ peaks. Writing the valleys as $(s_i,t_i)$ in path order gives strictly increasing subsets $S,T\subseteq[1,n-1]$ of cardinality $v$, with $s_i\ge t_i$. Conversely each such pair recovers the path: start east, end south, and change from south to east at the specified valleys. Its peaks have coordinates $(s_1,0),(s_2,t_1),\ldots,(n,t_v)$, with the single peak $(n,0)$ if $v=0$. Thus Kurkov's peak-height-minus-peak-count statistic equals $n-1-v+H$.

## The update as a weighted path count

Initialize $v_i=1$ for $1\le i\le m$, and for $i=1,\ldots,m-1$, $j=i+1,\ldots,m$ replace the two old entries simultaneously by

$$
(v_i+z^{r(j-i)}v_j,\;zv_i+v_j).
$$

As in the conjecture save $t_1=1$ and $t_{i+1}=v_{i+1}$ after row $i$. At the point $(j,i)$, the inputs $v_i,v_j$ are the incoming east and south weights. The two outputs are the outgoing east and south weights. Straight passage costs $1$, an east-to-south turn costs $z$, and a south-to-east turn costs $z^{r(j-i)}$. At a diagonal point an incoming south path has only the east continuation, with turn weight one. The initial south weights are all one: each path starts east along the top boundary and makes its first south turn there with unit weight. Later east-to-south turns count the remaining peaks. The final arrival at $(n,n)$ is south and has weight $t_n$. Processing sites with $j>n$ cannot affect it, since a path moves only east and south. This accounts for every path once, for every $m\ge n$. Consequently

$$
t_n=\sum_{P} z^{v(P)+r H(P)} .
$$

For $r=1$ replace $(S,T)$ by $([1,n-1]\setminus T,[1,n-1]\setminus S)$. The condition $s_i\ge t_i$ is equivalent to $\#(T\cap[1,j])\ge\#(S\cap[1,j])$ for every $j$, so the new pair is admissible. It has $n-1-v$ valleys and the same difference $\sum S-\sum T=H$. This involution proves the first update identity.

## The doubled exponent and Dyck area

At each $j=1,\ldots,n-1$, form an up-step if $j\in T\setminus S$, a down-step if $j\in S\setminus T$, and a level step otherwise, distinguishing membership in both from membership in neither. This is a two-colored Motzkin excursion. The height after $j$ is $h_j=\#(T\cap[1,j])-\#(S\cap[1,j])$. The sum of these heights, equivalently of the heights before the steps, is $H$. Indeed each $t_i$ contributes one to $h_j$ for $t_i\le j<s_i$. Also $v$ is the number of up-steps plus the number of both-membership level steps.

Enclose the excursion in an initial $U$ and final $D$, replacing its up, down, both and neither steps respectively by $UU,DD,UD,DU$. This is a bijection to ordinary Dyck paths of semilength $n$: the pair boundaries lie at positive odd heights, where the reverse replacement is well defined. In the expanded path sum the heights immediately before all its up-steps. For a Motzkin step starting at height $h$, the four contributions are $4h+3,0,2h+1,2h$ respectively. Subtract the baseline $2h$ in each case. Each up-step from level $h$ pairs with a down-step from level $h+1$, giving combined excess one. A both step contributes one extra, and a neither step contributes zero. The initial enclosing $U$ starts at height zero. Hence the sum is $2H+v$.

This up-step height sum is the usual Dyck area statistic for the Carlitz–Riordan $q$-Catalan polynomials. Indeed a first-return decomposition $UADB$ adds $|A|$ to the sum of the two component statistics, with $|A|$ the semilength. Its bivariate series therefore satisfies $C(x,z)=1+xC(zx,z)C(x,z)$, the defining equation of A227543. This proves the doubled-exponent assertion. [A227543](https://oeis.org/A227543)

## Antidiagonal sums

By the first update identity the antidiagonal series is $1+\sum_{n\ge1}\sum_P q^{n+v+H}$. In the same expanded Dyck path give an up-step from height $d$ weight $q^{1+\lceil d/2\rceil}$. The initial $U$ contributes exponent one. For a Motzkin step from height $h$, the four exponent contributions from its pair are now $2h+4,0,h+2,h+1$. Subtract the baseline $h+1$. Each matched up/down pair again has combined excess one, each both step adds one, and each neither step adds zero. Since there are $n-1$ Motzkin steps, the total exponent is $n+H+v$.

Let $F_d$ be the generating function for excursions based at height $d$ with these weights. First return gives $F_d=(1-q^{1+\lceil d/2\rceil}F_{d+1})^{-1}$. Expanding from $d=0$ produces the Stieltjes fraction with successive numerators $q,q^2,q^2,q^3,q^3,\ldots$, exactly A227309. The expansion is valid as a formal series, since a path contributing to degree $N$ has at most $N$ up-steps. [A227309](https://oeis.org/A227309)
