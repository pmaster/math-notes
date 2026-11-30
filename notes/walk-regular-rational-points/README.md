# Rational points on the walk-regular curves

Let $h_d(x,y,z)$ be the sum of all monomials of degree $d$ in three variables. Kiermaier, Kurz, Solé, Stoll and Wassermann asked whether the only rational projective zeros in odd degree $d\ge3$ are the permutations of $(1,-1,0)$. They proved this in degrees 3 and 5. The question also describes the possible nonprincipal eigenvalues of strongly walk-regular graphs. [Conjecture 4.4 and the known cases](https://doi.org/10.1007/s10623-022-01118-z)

Van Dam and Omidi proved that a connected regular four-eigenvalue graph outside the all-odd family can be strongly walk-regular for at most one walk length. The bounds below apply across coordinate triples on the associated curves. [Van Dam and Omidi, 2013](https://arxiv.org/abs/1208.3067)

## A restriction in every odd degree

Any additional rational point can be scaled and permuted into the form $(a,b,-c)$ with $0<b<a<c<a+b$. Write $g=c-a$. The following tests apply to **all heights**.

- For $d\ge5$, $2g<b$.
- For every odd $d\ge3$, $c^{d+1}<2(d+2)a^{d+1}$. If $a\ge2b$, then $(d+2)g<2(2b+g)$.
- Write $b/g=B/G$ in lowest terms. No point can have $B\le100$. This excludes 3,043 reduced slopes in every odd degree.

Here is why the normalization is available. A zero with a vanishing coordinate is one of the three known points, by the geometric sum in the other two coordinates. Three positive coordinates cannot give a zero. When $c\le a$, the coefficients of $1/((1-at)(1+ct))$ are nonnegative, and division by $1-bt$ makes the degree-$d$ coefficient positive. When $c\ge a+b$, change the sign of the triple. Its elementary symmetric functions satisfy $e_1\ge0$, $e_2<0$, $e_3>0$. In $1/(1-e_1t+e_2t^2-e_3t^3)$ the term using one cubic and $(d-3)/2$ quadratics has positive coefficient. Finally, primitive integral coordinates are pairwise coprime, since a prime dividing two coordinates must divide the third. Equality $a=b$ in primitive coordinates would give $a=b=1$ and $1<c<2$.


## The first open degree

At degree seven every primitive integer zero $(x,y,z)$ satisfies $3\mid xyz$ and $9\mid x+y+z$. In particular the case in which all three coordinates are units modulo three is excluded. The other residue classes still leave a rational-point problem.

To obtain the divisibility restriction, suppose all three coordinates are units at three and put $S=x+y+z$, $R=xyz$. The symmetric degree-seven equation forces $-SR>0$ and every prime congruent to three modulo four to occur in it to even order. Hence $-SR$ is a sum of two squares. A calculation at two gives $(-SR)A^2=(2(y+z))^2N$ for an integer $A$, with $N$ congruent to three modulo four and $y+z$ nonzero, after permuting the even coordinate to the first position. A sum of two squares cannot have this form, by descent modulo four. With $3\mid R$ established, the symmetric equation also gives the divisibility by nine. [Arithmetic proof](degree-seven.md)

The file [WalkRegular.lean](WalkRegular.lean) checks the two divisibility results for the normalized coordinates, the half-gap bound and both degree-dependent estimates. It uses Lean v4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The first two known degrees and the question of all rational points are as stated in the original paper.

## Bounds from the divided difference

Put $s=d+2$. Clearing the divided difference of $t^s$ gives

$$
(a-b)c^s=(b+c)a^s-(a+c)b^s.
$$

Consequently $c^s/(b+c)<(a^s-b^s)/(a-b)\le s a^{s-1}$. Since $b<c$, this gives the power bound. Also $(1+g/a)^s<1+(2b+g)/(a-b)$. Bernoulli's inequality gives the claimed linear bound when $a\ge2b$.

For the half-gap bound, suppose $g\ge b/2$. Write $E_s=(a-b)c^s-(b+c)a^s+(a+c)b^s$ and $F_s=(c-a)c^s-(a+c)b^s$. Direct expansion at $b=2u$, $a=2u+v$, $c=3u+v+w$, with $u,v>0$ and $w\ge0$, gives $E_7>0$ and $F_7\ge0$. Both expansions have nonnegative coefficients, and the coefficient of $u^7v$ in $E_7$ is positive. The identities

$$
E_{s+1}=aE_s+(a-b)F_s,\qquad
F_{s+1}=bF_s+(c-b)(c-a)c^s
$$

propagate these signs to every $s\ge7$, contradicting $E_s=0$. The Lean proof checks the expansions and induction.

### The slope certificate

Rescale so that $b=B$, $g=G$, and denote $a$ by $A$. This normalization allows **any rational** $A>B$. With $M=\lceil 2B/G\rceil$, the linear bound handles $A\ge2B$. For $B<A<2B$ the power bound requires

$$
(1+G/(2B))^{s-1}<2s.
$$

The left side divided by $s$ is nondecreasing once $sG\ge2B$. It exceeds the required threshold eventually because $(1+G/(2B))^M\ge2$. Thus only finitely many degrees can occur for each fixed rational slope, even without a bound on $A$.

To discard a remaining degree, set $U=A(A+G)$. The integer polynomial $P_d(A)=h_d(A,B,-A-G)$ has generating function $1/((1-Bt)(1+Gt-Ut^2))$. Its coefficient at $U^r$ is

$$
\sum_{j=0}^{d-2r}\binom{r+j}{j}(-G)^j B^{d-2r-j}.
$$

For $d=2m+1$ the top coefficient is $B-(m+1)G$. When this vanishes, the next coefficient is $(m+1)(m+2)(2m+3)G^3/6>0$. These are also the possible leading coefficients in $A$, since $U$ is monic in $A$.

For each pair $(B,G)$ and remaining odd degree, the certificate supplies a prime which does not divide that leading coefficient. At such a prime the denominator of a rational root would be invertible. Checking that $P_d$ has no root in the residue field therefore excludes **all** rational $A$ at once.

Run the independent verifier from this directory with Python 3.

~~~sh
python verify_slope.py slopes-100.json
~~~

It checks all 148,696 prime witnesses, every residue at each prime, the leading coefficients, and the uniform bound at the first omitted odd exponent. It computes the coefficients by multiplying three geometric series. The generator uses the third-order recurrence for $h_d$. The SHA-256 of the certificate is `c025395e8ef0a1317efecc6f719c873d6feb294d8d5f964a2e1a991747486f50`. The finite certificate is checked in Python. The general projective rational-point conjecture remains open.
