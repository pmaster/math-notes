# The zeros of Granvik's odd-column sums

For a positive integer $n$, let $S(n)$ be the sum of the odd-numbered columns in row $n$ of Mats Granvik's triangle A389524. Then

$$
S(n)=0\quad\Longleftrightarrow\quad
n\notin\{1,4\}\ \text{and}\ n\ne xy+yz+zx\ \text{for all positive integers }x,y,z.
$$

In particular the sequence has finitely many zeros. Sixteen indices are known, and the unconditional theorem of Borwein and Choi permits at most one further index. Their conditional result under the generalized Riemann hypothesis gives exactly the sixteen below. The proof here uses their unconditional upper bound. [Granvik's question](https://mathoverflow.net/questions/501319) · [The sequence A389526](https://oeis.org/A389526) · [Borwein and Choi, Theorem 1.1](https://www.sfu.ca/~schoia/paper/rep.pdf)

$$
2,\ 6,\ 10,\ 18,\ 22,\ 30,\ 42,\ 58,\ 70,\ 78,\ 102,\ 130,\ 190,\ 210,\ 330,\ 462.
$$

### 1. From the triangle to a partition statistic

We use the original program, the displayed table, and the OEIS convention. The first column is $T(n,1)=[n=1]$, and the sum includes the final column when $n$ is odd. These two details fix typographical discrepancies in the question. For $k\ge2$, entries above the diagonal are zero and entries on or below it satisfy

$$
T(n,k)=1+\sum_{i=1}^{k-1}T(n-i,k-1)-\sum_{i=1}^{n-1}T(n-i,k).
$$

Write $C_k(q)=\sum_n T(n,k)q^n$. Peter Taylor observed that subtracting consecutive rows gives $C_1=q$ and $C_k=q^k+(q-q^k)C_{k-1}$, hence

$$
C_k(q)=q^k\sum_{j=1}^k\prod_{i=j}^{k-1}(1-q^i).
$$

In a term of this expansion, adjoin $k$ to the subset of smaller parts selected from the product. Each distinct-part partition $\lambda$ with largest part $k$ occurs for precisely $\min(\lambda)$ choices of $j$, with sign $(-1)^{\ell(\lambda)-1}$, where $\ell$ counts its parts. The total over all columns is therefore the divisor count $\tau(n)$ by Uchimura's weighted partition identity. Earlier work also derives the full row sum directly from this triangle. [Taylor's column formula](https://mathoverflow.net/questions/501319#comment1347413_501319) · [Bressoud and Subbarao](https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/on-uchimuras-connection-between-partitions-and-the-number-of-divisors/C1DDBA634790DAB313FFEBEE5253030A) · [Stone's proof for the triangle](https://github.com/blakestone-x/math/tree/2acae8bd092d0fec3726be6fea9eed42875fa085/A389524) · [Earlier proof of the three A389524 identities](https://github.com/lefttosolve2/open-math-agents/pull/28667)

Let $F(z,q)=\sum_{k\ge1}z^k C_k(q)$, and use $(a;q)_h=\prod_{i=0}^{h-1}(1-aq^i)$. For a partition with $h$ distinct parts $0<d_1<\cdots<d_h$, put $g_i=d_i-d_{i-1}$ with $d_0=0$. Each gap is positive. Its contribution to $z^{d_h}q^{\sum d_i}$ is $(zq^{h-i+1})^{g_i}$. The factor $d_1=g_1$ in the weight introduces one additional denominator $1-zq^h$ when the first gap is summed. Multiplying the geometric series gives

$$
F(z,q)=\sum_{h\ge1}
\frac{(-1)^{h-1}z^h q^{h(h+1)/2}}{(1-zq^h)(zq;q)_h}.
$$

All these identities hold coefficient by coefficient. Since $-F(-1,q)$ takes odd columns with positive sign and even columns with negative sign, its $q^n$ coefficient is $2S(n)-\tau(n)$.

Let $\bar\alpha(n)$ count overpartitions of $n$ with even Dyson rank minus those with odd Dyson rank. The rank is the largest part minus the number of parts. Lovejoy's rank generating function, evaluated at $z=-1$, gives

$$
\sum_{n\ge0}\bar\alpha(n)q^n
=\sum_{h\ge0}\frac{(-1;q)_h q^{h(h+1)/2}}{(-q;q)_h^2}
=1-2F(-1,q).
$$

The last equality follows from $(-1;q)_h=2(-q;q)_{h-1}$ for $h>0$. Comparing coefficients gives the identity used below. [Lovejoy, Proposition 1.1](https://lovejoy.perso.math.cnrs.fr/frobrank2.pdf)

$$
4S(n)=2\tau(n)+\bar\alpha(n)\qquad(n\ge1).
$$

### 2. When the class number equals half the divisor count

Let $H(D)$ be the Hurwitz class number of discriminant $-D$, with imprimitive forms included. For every positive $n$,

$$
H(4n)\ge \tau(n)/2,
$$

with equality precisely when $n$ has no positive representation $xy+yz+zx$.

To see this, use the unique reduced representatives $[A,B,C]$ with $|B|\le A\le C$ and $B\ge0$ on either boundary $|B|=A$ or $A=C$. The diagonal forms $[A,0,C]$ are indexed by unordered factor pairs $AC=n$. A pair $A<C$ contributes one and the square pair contributes one half. Their total contribution is exactly $\tau(n)/2$. Every other class has positive weight.

For an off-diagonal reduced form of discriminant $-4n$, the middle coefficient is even. Put $v=|B|/2$. Then $A,C\ge2v>0$ and

$$
n=AC-v^2=(A-v)v+v(C-v)+(C-v)(A-v).
$$

Conversely, order any positive representing triple as $x\le y\le z$. The form $[x+y,2x,x+z]$ is reduced, has nonzero middle coefficient, and has discriminant $-4n$. This proves the criterion, including the boundary cases.

Mordell's representation formula gives its quantitative version. Let $R(n)$ count ordered positive triples with $xy+yz+zx=n$. If triples with one zero receive half weight, the count becomes $3H(4n)$. The triples with a zero contribute $3\tau(n)/2$, so $R(n)=3(H(4n)-\tau(n)/2)$. In particular, for $n\equiv2\pmod4$, the next section gives the exact value $S(n)=-R(n)/3$. [O'Sullivan, Corollary 5.3](https://fsw01.bcc.cuny.edu/cormac.osullivan/Research/topographs-revised.pdf)

### 3. The zero set

Bringmann and Lovejoy express $\bar\alpha$ in terms of $H$ and the number $r_3(t)$ of ordered signed representations of $t$ by three squares. For odd $n$ their formulas give $\bar\alpha(n)\ge0$, so $S(n)>0$. For $n\equiv2\pmod4$, they give $\bar\alpha(n)=-4H(4n)$. Thus $S(n)=\tau(n)/2-H(4n)$, and the criterion above applies. [Bringmann and Lovejoy, Corollary 1.2(i)](https://arxiv.org/pdf/0712.0631)

For $n=4m$ their formula gives

$$
4S(4m)=2\tau(4m)-16H(4m)-r_3(m)/3
\le 6\tau(m)-8\tau(m)<0.
$$

Here $\tau(4m)\le3\tau(m)$ follows by comparing the exponents of 2, and $H(4m)\ge\tau(m)/2$ follows from the diagonal forms.

Every odd $n\ge3$ is represented by $(1,1,(n-1)/2)$. Every $4m\ge8$ is represented by $(2,2,m-1)$. The integers 1 and 4 are unrepresented and give $S(1)=1$ and $S(4)=-1$. This proves the stated equivalence. Borwein and Choi identify eighteen unrepresented integers, including 1 and 4, and prove there are at most nineteen. Removing these two gives the asserted bound.

If one keeps the printed upper limit $\lfloor n/2\rfloor$ in the odd-column sum, the value on an odd row changes to $S(n)-n$, since $T(n,n)=n$. This alternate sequence also has finitely many zeros. Indeed, the class number bounds in the remarks following Bringmann and Lovejoy's Corollary 1.2 give $\lvert\bar\alpha(n)\rvert\ll_\epsilon n^{1/2+\epsilon}$. Together with $\tau(n)\ll_\epsilon n^\epsilon$, this gives $S(n)=o(n)$. The even rows are unchanged. [Bringmann and Lovejoy](https://arxiv.org/pdf/0712.0631)

Run `python check.py` to compare the column sums, independently enumerated reduced forms and positive triples through $n=1000$. The script also checks the original recurrence without differencing through $n=34$.

[ReducedForms.lean](ReducedForms.lean) proves the correspondence between positive triples and off-diagonal reduced witnesses, as well as the representation assertions for the odd and divisible-by-four cases, in Lean 4.33.1. Sections 1 and 3 use the published partition and class number theorems cited above.
