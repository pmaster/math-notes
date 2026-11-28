# Exact roller coaster counts at lengths 30 through 33

Peter Master with OpenAI Codex, November 28, 2026.

Exactly four permutations attain the maximum roller coaster score at each of lengths 30 and 32. At lengths 31 and 33 there are 1,024 maximizers each. The counts include all permutations, with reversals and complements counted separately.

| Length $n$ | Maximum score $T_n$ | Maximizing permutations |
|---:|---:|---:|
| 30 | 11,863,992,638 | 4 |
| 31 | 24,525,731,250 | 1,024 |
| 32 | 50,650,675,297 | 4 |
| 33 | 104,569,114,183 | 1,024 |

Ahmed and Snevily define the score as the total number of monotone runs over all position subsequences of length at least three. They conjecture four maximizers at even lengths and a power of two at odd lengths $n=2k+1$, with exponent at most $k+1$. The table verifies those predictions in the four indicated lengths. Their all-length multiplicity conjecture remains open. [Ahmed and Snevily, *Some properties of Roller Coaster permutations*](https://tanbir.github.io/files/preprints/ahmed_snevily_roller_coaster_permutations.pdf)

## Scoring a permutation one rank at a time

Number positions $0,\ldots,n-1$. Each eligible subsequence contributes one run plus one for each interior turn. In a subsequence containing positions $i<j<k$ consecutively, $j$ is a turn precisely when its entry exceeds both neighboring entries or is smaller than both of them. There are $2^{i+n-1-k}$ subsequences containing this consecutive triple. Positions before $i$ and after $k$ are free, and all intervening positions must be omitted. This is the weighted-triple formula of Botler and Netto. [Botler and Netto, *New Bounds on Roller Coaster Permutations*, Theorem 1](https://doi.org/10.5753/etc.2021.16378)

We use Aryan Poonacha's subset recurrence, which places the ranks from smallest to largest. Suppose the positions of the already placed ranks form $S$ and the next rank goes at $j$. For a set $A$ of positions write

$$
L_j(A)=\sum_{i<j,\ i\in A}2^i,
\qquad R_j(A)=\sum_{k>j,\ k\in A}2^{n-1-k}.
$$

The new contribution centered at $j$ is

$$
g_j(S)=L_j(S)R_j(S)+L_j(S^c)R_j(S^c).
$$

The two terms count endpoints below and above the rank at $j$. Membership of $j$ in $S$ makes no difference to this formula. Let $D(A)$ be the best sum of contributions centered at positions in $A$ when $A$ receives the lowest $|A|$ ranks. Then

$$
D(\varnothing)=0,\qquad
D(A)=\max_{j\in A}\bigl[D(A\setminus\{j\})+g_j(A)\bigr].
$$

The last rank placed in $A$ determines $j$, so this accounts for every order exactly once. The number of optimal orders $C(A)$ is the sum of $C(A\setminus\{j\})$ over all maximizing choices of $j$, with $C(\varnothing)=1$. Adding the one-run contribution $2^n-1-n-\binom n2$ to the full-set value gives $T_n$.

## Reversal and the middle ranks

Reversing positions exchanges left and right, preserving both $D$ and $C$. The [full-table program](turns.c) stores one value per reversal orbit. The [middle-layer program](middle.c) stops at $m=\lfloor n/2\rfloor$. If $n=2m$, choose the set $A$ of the lowest $m$ ranks and let $B=A^c$. The best full turn sum for that choice is $D(A)+D(B)$. Indeed, the upper ranks can be placed in decreasing order, since $g_j(S)=g_j(S^c)$.

If $n=2m+1$, choose also the middle position $j\notin A$ and put $B=(A\cup\{j\})^c$. The turn sum is now $D(A)+g_j(A)+D(B)$. In either parity a maximizing choice contributes $C(A)C(B)$ permutations. Every permutation has a unique lower set and, in odd length, a unique middle position. The program counts each reversal orbit of lower sets with multiplicity two, except for a reflection-invariant lower set, which has multiplicity one. It enumerates all middle-position choices for each representative.

The middle-layer program stores the best values for only two adjacent cardinalities. It reconstructs path counts on the winning half sets once the optimum is known. Both programs use 40 bits per stored score. Any partial rank order extends to a permutation, and all its remaining turn contributions are nonnegative. The total number of turns is at most the total length of all subsequences, $n2^{n-1}$, since each position appears in $2^{n-1}$ subsequences. For the full supported range $n\leq34$, $n2^{n-1}\leq34\cdot2^{33}<2^{39}$. The half-set multiplicities fit in a 64-bit integer since $17!<2^{64}$. The middle-layer program also checks the additions and products used to form the reported counts.

## Reproduce the values

From this directory, using a 64-bit machine with GCC or Clang and Python 3, run

```sh
cc -O3 -std=c11 turns.c -o turns
cc -O3 -std=c11 middle.c -o middle
python3 verify-small.py ./turns ./middle
./turns 30
./turns 31
./middle 32
./middle 33
```

Each C program prints the length, maximum score and multiplicity on one line. The four output rows are in [results.tsv](results.tsv). The larger runs require several gigabytes of RAM. At length 33 the two largest score layers alone occupy about 5.13 GiB.

The [independent small-order check](verify-small.py) enumerates all permutations and all eligible subsequences directly for $3\leq n\leq7$. It checks both C programs against the defining run count. The maximizing multiplicities in that range are $4,4,8,4,16$. The two C programs also agreed at lengths 17, 19 and 24, giving respectively $(798783,128)$, $(3597020,256)$ and $(146867861,4)$ for the maximum and its multiplicity.
