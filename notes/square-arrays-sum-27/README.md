# Counting square-entry arrays with every adjacent block summing to 27

R. H. Hardin defined $a_n$ to be one quarter of the number of $n\times n$ arrays of squares in which every adjacent $2\times2$ block sums to 27. For $n\ge2$, the entry alphabet is $S=\{0,1,4,9,16,25\}$. With $a_0=a_1=0$, the generating function proposed in 2009 by Maksym Voznyy is

$$
\sum_{n\ge0}a_n x^n=
\frac{x^2(-7-15x+19x^2+32x^3-8x^4)}
{(x-1)(2x+1)(2x-1)(2x^2-1)}.
$$

[OEIS A159227](https://oeis.org/A159227)

There is also a formula for the number at each size. For every $m\ge1$,

$$
a_{2m}=3\cdot4^m+2^m-7,\qquad
a_{2m+1}=\frac{13\cdot4^m+3\cdot2^m}{2}-7 .
$$

## Two rows at a time

For neighboring rows let $s_j$ be the sum of the two entries in column $j$, numbered from zero. The block condition is exactly $s_{j+1}=27-s_j$. Recording $s=s_0$ determines all the column sums of this pair of rows.

After choosing the first $h$ such sums, keep sets $U,V\subseteq S$ of possible entries in the current row at even and odd columns. Start with $(S,S)$. A letter $s\in\{0,\ldots,27\}$ takes this pair to

$$
\bigl(\{s-u:u\in U\}\cap S,\ 
      \{27-s-v:v\in V\}\cap S\bigr).
$$

Discard a state with an empty coordinate. Given the sums and any allowed final entry of a column, subtraction recovers all the preceding entries of that column uniquely. Conversely this reconstruction gives a valid array, and its entries determine the recorded sums. Different columns can therefore choose their terminal entries independently. For width $n$, a word ending at $(U,V)$ accounts for

$$|U|^{\lceil n/2\rceil}|V|^{\lfloor n/2\rfloor}$$

arrays. The full $n\times n$ count $T_n$ sums these weights over words of length $n-1$.

## The recurrence

Let $M_{uv}$ be the number of letters taking state $u$ to live state $v$. From the initial state there are 24 other reachable states, and no transition returns to the initial state. The possible sizes $(a,b)=(|U|,|V|)$ after at least one letter are

$$
(1,1),\ (1,2),\ (1,4),\ (2,1),\ (2,2),\ (4,1).
$$

For each of these pairs let $F$ be its indicator column and put $q=ab$. The following finite identity holds at every one of the 24 states:

$$
q^3 M^6 F+14q M^2 F=7q^2 M^4 F+8F.
$$

All 144 scalar identities are checked by the included program using exact integers. It forms the state transition table directly from $S$ and 27. Each multiplication by $M$ takes the sum over the successor states, counted with the multiplicity of their letters. [Finite verifier](verify.py)

For $n\ge2$, multiply the identity on the left by the initial row of $M^{n-1}$. It is supported on the 24 states, so the identity applies. Multiply by the width-$n$ weight for $(a,b)$ and sum over the six pairs. Increasing the width by two multiplies its weight by $q$. Therefore

$$T_{n+6}+14T_{n+2}=7T_{n+4}+8T_n\qquad(n\ge2).$$

The same transfer gives $T_2,\ldots,T_7=28,88,180,412,772,1684$. These six values and the recurrence imply $4\mid T_n$ for every $n\ge2$. Dividing by four gives the recurrence for $a_n$ and initial values $7,22,45,103,193,421$. The denominator obtained directly from the recurrence is $(1-x^2)(1-2x^2)(1-4x^2)$. Substitution of the initial values in the numerator and cancellation of $1+x$ gives the displayed generating function.

On each parity the characteristic polynomial is $(z-1)(z-2)(z-4)$. The two explicit formulas above satisfy the recurrence and give the six initial values, which determines both subsequences. A second calculation counts arrays directly by adjoining an entire bottom row at a time. It checks all six initial values independently. [Row-by-row check](rowcheck.py)

[A direct count with a nine-row transition table](TransitionTable.md) gives the two closed forms by summing geometric series.
