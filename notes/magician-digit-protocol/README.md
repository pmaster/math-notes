# Revealing one digit to determine $n$ others

Peter Master with OpenAI Codex

A spectator writes $b^n$ digits in base $b\ge2$. The assistant reveals a position and its digit. The magician must then specify the positions and values of $n\ge1$ other digits. Karl asked what happens when $n<b$, after giving a protocol for $n\ge b$ that generalizes almost_okay's binary method. [Original question](https://math.stackexchange.com/questions/5143645/), [binary method](https://math.stackexchange.com/a/5143428/) and [Karl's protocol](https://math.stackexchange.com/a/5143512/).

**Theorem.** A protocol exists for every $b\le 2n$. When $n=1$, a protocol exists exactly for $b=2$.

Thus some cases with $n<b$ are possible and others are impossible. The case $n\ge2$, $b>2n$ remains open here. The source records almost_okay's computational obstruction for $b=3$, $n=1$.

## A protocol for $3\le b\le 2n$

Reserve $n$ data positions $D_k$ and $n$ control positions $C_t$, with indices modulo $n$. There is room because $b^n\ge 2n$. Split the digits into two intervals $P_0=\{0,\dots,s-1\}$ and $P_1=\{s,\dots,b-1\}$, where $s=\lfloor b/2\rfloor$. Each interval has length at most $n$. Write $j(z)$ for the zero-based position of digit $z$ in its interval.

For $0\le t<n$ and $h=0,1$, define a data word $w_{t,h}$ by putting each $z\in P_h$ into position $D_{t+j(z)}$ and filling all remaining positions with $b-1$. These $2n$ words are distinct. A word of type 0 has its unique zero at $D_t$. A word of type 1 has no zero and has its unique $s$ at $D_t$, since $s<b-1$.

There are exactly $b^n-2n$ other data words. Fix a bijection between them and the unreserved positions, for example by listing both in order.

- If the data word is outside the list of exceptional words, reveal its assigned position. Its index tells the magician all $n$ data digits.
- For data word $w_{t,h}$, let $z$ be the digit at $C_t$. If $z\notin P_h$, reveal $C_t$. The index gives $t$ and the digit singles out the interval $P_h$ that omits it. This recovers the data word.
- If $z\in P_h$, reveal $D_{t+j(z)}$. By construction its digit is $z$. The magician reads $h$ from its interval and subtracts $j(z)$ from the revealed index to get $t$. The magician now knows all $n$ data digits and the digit at $C_t$. Exactly $n$ of these are additional digits.

For $b=2$, the cited protocol covers $n\ge2$. When $b=2$, $n=1$, reveal the first position if the two digits agree and the second if they differ.

For example, when $b=3$, $n=2$, the exceptional data words are $02,20$ of type 0 and $12,21$ of type 1. The five remaining words label the five unreserved positions.

## Why one extra digit is impossible in larger bases

Now $n=1$, so the string has $b$ positions. A message fixes the revealed digit and the one further digit specified by the decoder. This describes a cylinder containing $b^{b-2}$ strings. There are $b^2$ possible messages. Covering all $b^b$ strings forces the cylinders to partition the strings, and every message occurs.

For each unordered pair of distinct positions $\{i,j\}$, group the cylinders that fix exactly this pair. Their union has an indicator $g_{ij}(x_i,x_j)$ with values in $\{0,1\}$. The sum of all these indicators equals 1. Take a difference in coordinate $i$, then a difference in coordinate $j$. Every other summand vanishes. Consequently

$$
g_{ij}(a,c)+g_{ij}(a',c')=g_{ij}(a,c')+g_{ij}(a',c)
$$

for any four digit values. The difference of two rows is constant. If two rows differ, one is all ones and the other all zeros, and comparing any row with the zero row shows it too is constant. If all rows agree, the indicator depends only on the column. Thus each nonconstant $g_{ij}$ depends on just one position.

Suppose $b\ge3$. No $g_{ij}$ can equal 1 everywhere, since a message revealing any third position must occur. The nonzero indicators describe nonempty stripes. Two stripes determined by different positions overlap, since the two digits can be assigned independently. All stripes therefore depend on the same position $c$.

For each possible value $v$ at $c$, the whole slice $x_c=v$ belongs to a single group with fixed pair $\{c,i(v)\}$. The slice consists of exactly $b$ cylinders, one for each digit at $i(v)$. Exactly one is reported by message $(c,v)$, so the remaining $b-1$ messages report position $i(v)$. Fix any $i\ne c$. Its $b$ possible messages come in groups of $b-1$, one group for each $v$ with $i(v)=i$. This requires $b-1$ to divide $b$, which rules out every $b\ge3$.

Subcube partitions over finite alphabets are studied by Filmus and coauthors. Here the extra restriction is that the label of a cylinder must be one of its own fixed positions together with its recorded value. [Irreducible subcube partitions](https://arxiv.org/abs/2212.14685).

The accompanying Python script checks the decoding rules on every ternary string of length nine and checks the predicted cylinders in four further parameter choices. Run it with Python 3. [Finite check](check.py).
