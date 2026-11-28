# A direct count by types of rows

Let $S=\{0,1,4,9,16,25\}$. The two sets in a state are the possible last entries in even and odd columns, numbering the columns from zero. A vertical sum $s$ in column zero replaces $(U,V)$ by

$$
((s-U)\cap S,\ (27-s-V)\cap S).
$$

Use the following table with both orientations of each listed pair. Braces around singleton sets are omitted. A coefficient counts the number of choices of $s$ from **each** state of the indicated type. Empty coordinates are discarded.

| Type | States, up to exchanging the two coordinates | Successors |
| --- | --- | --- |
| Start | $(S,S)$ | $4A+2B+2C$ |
| $A$ | $(\{0,1\},\{1,25\})$, $(\{1,9\},\{1,16\})$ | $A+2D+3E$ |
| $B$ | $(\{0,9,16,25\},1)$ | $B+4D$ |
| $C$ | $(\{0,9\},9)$ | $C+H$ |
| $D$ | $(1,u)$ for $u\in\{0,9,16,25\}$ | $2D$ |
| $E$ | $(0,25)$, $(9,16)$ | $F$ |
| $F$ | $(1,1)$ | $4E$ |
| $H$ | $(0,9)$ | $J$ |
| $J$ | $(9,9)$ | $2H$ |

All entries follow by subtracting the two coordinate sets from $s$ and $27-s$. Only $s\in\{1,2,9,10,17,18,25,26\}$ can survive, since this is already the full list for the start. For instance, from $(1,1)$ the surviving sums are $1,10,17,26$, giving $(0,25),(9,16),(16,9),(25,0)$. Interchanging the coordinates replaces $s$ by $27-s$ and preserves multiplicities.

For $n\ge2$, let $o=\lceil n/2\rceil$ and $e=\lfloor n/2\rfloor$. After the first sum the four type-$A$ states and the two orientations of each of $B,C$ each have one word ending there. At every later step their respective total multiplicities remain $4,2,2$, since each has exactly one outgoing transition within its type and receives nothing from the other types. Symmetry keeps the two orientations of each of $B,C$ equally frequent. Thus these types contribute

$$4\cdot2^n+4^o+4^e+2^o+2^e$$

to the number $T_n$ of arrays. In all other types each column has a unique terminal entry, so each word counts once.

Each further step introduces 16 words into $D$, 12 into $E$ and 2 into $H$. A word entering $D$ has $2^j$ continuations of length $j$. One entering $E$ has $4^{\lfloor j/2\rfloor}$, because the successive numbers of choices alternate between 1 and 4. For $H$ they alternate between 1 and 2. There are $n-1$ sums altogether. Summing over the step on which a word leaves $A,B,C$ gives

$$
T_n=4\cdot2^n+4^o+4^e+2^o+2^e+
\sum_{j=0}^{n-3}\left(16\cdot2^j+12\cdot4^{\lfloor j/2\rfloor}
                              +2\cdot2^{\lfloor j/2\rfloor}\right).
$$

The sum is empty at $n=2$. Evaluating the three geometric sums separately for even and odd $n$ yields

$$
T_{2m}=12\cdot4^m+4\cdot2^m-28,\qquad
T_{2m+1}=26\cdot4^m+6\cdot2^m-28
\qquad(m\ge1).
$$

The sequence in the question is $T_n/4$. [Original conjecture](https://oeis.org/A159227)
