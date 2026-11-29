# Counting the base-nine Kaprekar fixed points

Peter Master, with OpenAI Codex assistance, 29 November 2026

Let $a(n)$ count the $n$-digit integers fixed by descending-digit rearrangement minus ascending-digit rearrangement in base nine. Zero counts once at length one. The generating function is

$$
\sum_{n\ge1}a(n)x^n
=x+\frac{x^{17}}{(1-x^2)(1-x^{15})}
 +\frac{x^9}{(1-x^9)(1-x^5)}
 +\frac{x^5}{(1-x^5)(1-x^3)}.
$$

This proves the generating function and recurrence that Chai Wah Wu conjectured in April 2024 for Joseph Myers’s sequence. Anthony Kay and Katrina Downes-Ward gave the two special families of fixed points on p. 17 of their 2022 paper. They reported finding no other special fixed points, and on p. 18 conjectured uniqueness of the primitive proper regular fixed point in bases congruent to one modulo four. The proof below establishes the complete fixed-point classification in base nine. [OEIS A165125](https://oeis.org/A165125) · [Kay and Downes-Ward, §4](https://cs.uwaterloo.ca/journals/JIS/VOL25/Kay/kay5.pdf)

## From digit subtraction to finite linear systems

Sort the digits and repeatedly remove the smallest and largest while they differ. The successive distinct pairs $(l_i,r_i)$ are nested intervals with strictly decreasing widths $g_i=r_i-l_i$. Each occurs $m_i\ge1$ times. Any remaining digits are identical and lie in the final interval. Record either an empty center, or its digit $c$ and its positive multiplicity $z$. Every nonconstant sorted word gives exactly one such description. Conversely, write down the lower endpoints in order, followed by the center, followed by the upper endpoints in reverse order, all with their specified multiplicities. This recovers the sorted word.

The output depends only on this sorted word. Normally each pair contributes one output digit $g_i$ and one digit $8-g_i$. Four single-digit adjustments account for the borrow. Replace one $8-g_1$ by $9-g_1$ in the units column, and one $g_k$ by $g_k-1$ in the first higher column after the center, where $k$ is the number of distinct pairs. The $z$ central columns each produce an $8$. Indeed, the units subtraction borrows, all later low and central columns keep the borrow, and the first positive high-column difference clears it. The output retains the full width unless there is just one pair in total and its gap is one. If the largest gap is one, there is only one distinct pair type, and full width then means $m_1\ge2$.

The conditions on a nonconstant histogram are now that the output retains its width and that its nine digit counts equal the input counts. These conditions are necessary, and sufficient because applying the map to an integer with that output histogram repeats the same subtraction. Each admissible histogram therefore gives exactly one fixed integer. A constant word maps to zero, already counted separately.

For each chain and center, shift the lower bounds of all multiplicities to zero. The nine count equalities have the form $A v+d=0$ with $v$ a vector of nonnegative integers. A row with a strictly positive constant and nonnegative coefficients is impossible, as is its negative. The accompanying standard-library Python verifier tests this condition on the original rows and on their exact integer row reductions. It generates all 9,231 chains. Of their 31,510 disjoint center cases, 31,505 have such an impossible equation. The remaining five have the following solutions. In the table, $ij$ denotes the digit pair $(i,j)$, the multiplicities are in the displayed order, and $a,b$ are independent positive integers. [Exhaustive verifier](verify.py)

| Pairs | Center | Pair multiplicities | Center multiplicity | Length |
|---|---|---|---|---|
| 08, 18, 17, 27, 26, 36, 35, 45 | 4 | $a,b,b,b,b,b,b,b$ | $b$ | $2a+15b$ |
| 18, 27, 36, 35 | 5 | $a,a,a,a$ | $a$ | $9a$ |
| 18, 28, 27, 36, 35 | 5 | $a,b,a,a+b,a$ | $a+b$ | $9a+5b$ |
| 28, 36 | 5 | $a,a$ | $a$ | $5a$ |
| 28, 38, 36 | 5 | $a,b,a$ | $a+b$ | $5a+3b$ |

For each surviving system the verifier checks the displayed parameter columns against the original equations in the unshifted multiplicities. Their number equals the nullity, and each parameter is recoverable as one of the original coordinates. Thus they are linearly independent, span the full real solution space, and parameterize exactly its positive integral solutions. Running `python verify.py` checks the table, the polynomial identity below, and an independent direct subtraction count at every width through ten.

## Generating function and recurrence

The first row contributes $x^{17}/((1-x^2)(1-x^{15}))$. The next two rows combine to give lengths $9a+5u$ with $a\ge1$, $u\ge0$. The final two combine to give $5a+3u$ with $a\ge1$, $u\ge0$. Each parameter choice contributes one fixed point. Adding zero gives the displayed series $F(x)$.

Write $D(x)=x^{23}-x^{21}+x^{20}-x^{18}+x^{17}-x^{15}-x^8+x^6-x^5+x^3-x^2+1$. Multiplying the displayed series by this polynomial gives

$$
D(x)F(x)=x\bigl(x^{23}+x^{22}-x^{21}+x^{20}+2x^{19}-x^{18}+x^{17}+3x^{16}
-2x^{15}+3x^{13}-x^{12}+2x^{10}-x^9+2x^7-x^5+x^4+x^3-x^2+1\bigr).
$$

This is Wu’s numerator. For $n>24$ the coefficient of $x^n$ on the right is zero, so the coefficients on the left give his recurrence.
