# Fixed points of the base-six Kaprekar map

Peter Master, with OpenAI Codex assistance, 29 November 2026

For a positive integer written in base six, subtract the ascending permutation of its digits from the descending permutation. Let $a(n)$ count the fixed points with $n$ digits, counting zero once at $n=1$. Then

$$
\sum_{n\ge1}a(n)x^n=
\frac{x(-x^{14}+x^8-x^5+x^4-x^2-x-1)}
{(x-1)^3(x+1)^2(x^2+1)(x^2+x+1)(x^4+x^3+x^2+x+1)}.
$$

Joseph Myers introduced this counting sequence. Chai Wah Wu conjectured its generating function and recurrence in April 2024. Anthony Kay and Katrina Downes-Ward later listed families of base-six fixed points and counted the members of each family. Section 4.1 of their paper leaves open whether the list is exhaustive. Here we prove exhaustiveness by reducing it to 554 explicit linear-arithmetic claims, each covering arbitrary digit multiplicities. [OEIS A165066](https://oeis.org/A165066) · [Kay and Downes-Ward, §4](https://arxiv.org/html/2408.12257v1#S4)

The complete Lean proof starts with the integer operation on sorted base-six digits. It proves both the recurrence and the generating function from that definition, including the correspondence with the digit-count families and their enumeration. Run `lake env lean notes/base-six-kaprekar/Proof.lean` in this repository to check it. [Complete Lean proof](Proof.lean)

## The fixed digit counts

Write $h_j$ for the number of copies of digit $j$. The nonzero fixed points are in bijection with the following disjoint families of vectors $(h_0,\ldots,h_5)$. All parameters are integers.

| Digit counts | Parameters |
|---|---|
| $(a,b,b,b,b,a+v)$ | $a,b\ge1$ and $0\le v<b$ |
| $(0,u,t,t,u,t)$ | $t\ge1$ and $0\le u\le t$ |
| $(1,t-1,t+1,t,t+1,0)$ | $t\ge1$ |

The first row combines Kay and Downes-Ward’s symmetric and almost-symmetric types. The second combines their zero-free types, including the triad and uniform cases. The last is their single-parameter family.

## Proof of exhaustiveness

Sort the input digits. Pair the smallest with the largest, remove the two and repeat until the remaining digits are all equal or the list is empty. Each unequal pair $(i,j)$ satisfies $0\le i<j\le5$. The distinct pairs, in the order in which they occur, form a chain of strictly nested intervals. Consecutive intervals may share an endpoint. Each new interval has smaller width, so the chain has at most five distinct pairs. Give each pair a positive integer multiplicity. The remaining $z\ge0$ digits are copies of some $c$ between the endpoints of the innermost interval. If $z=0$, any such $c$ describes the same input. An input with no unequal pair maps to zero.

Conversely, any such chain, its positive multiplicities and these central digits give a sorted word. Reading the lower endpoints inward, followed by the central digits and then the upper endpoints outward, recovers that word. Thus the list of cases covers every nonconstant histogram, independently of the digit length.

Let $g_1,\ldots,g_m$ be the successive positive differences $j-i$, with repetitions. In the low-order half of the subtraction, we subtract the larger digit from the smaller one. The first low digit is $6-g_1$, and subsequent low digits are $5-g_2,\ldots,5-g_m$, since a borrow is already outstanding. The central $z$ columns, whose digit differences are zero, all produce $5$. The next column produces $g_m-1$, clearing the borrow. The remaining digits, from low to high, are $g_{m-1},\ldots,g_1$. The first and last exceptional digit adjustments both apply when $m=1$. These digits have the full input length unless $m=g_1=1$, when the leading digit is zero.

It follows that a case describes a nonzero fixed point exactly when the full-length condition holds and the output digit counts equal the input counts. Indeed the numerical output is uniquely determined by the input histogram. If it has the same histogram and length, applying the map to that output gives it back. Each fixed point in turn gives its own histogram, so the correspondence is one-to-one.

For each chain and central digit, the input and output counts above are affine functions of the pair multiplicities and $z$. The verification checks that the full-length and equal-count conditions hold if and only if one of the table’s three rows holds. There are 231 chains. Counting the choices of central digit gives 554 cases. Each check quantifies over all nonnegative integral $z$ and all positive integral multiplicities. Multiple descriptions of an empty center have no effect because the counting below uses the histogram parameters in the table.

The Python verifier generates chains by repeatedly choosing a contained interval. It asks Z3 whether the fixed-point condition and the stated classification can have different truth values. All 554 queries return unsatisfiable. An independently generated Lean certificate enumerates subsets of the 15 possible pairs, sorts by decreasing interval width and tests containment. Its 554 integer theorems use Lean’s arithmetic tactic. These files verify the linear classification. The connection to base-six subtraction and the following power series calculation are proved here. [Python verifier](verify.py) · [Lean certificate](Certificate.lean) · [Certificate generator](make_lean.py)

To replay the checks, run `python verify.py` with the Python package `z3-solver` installed. The script also checks all base-six integers with at most seven digits by ordinary subtraction. In the pinned Lean environment, run `lake env lean notes/base-six-kaprekar/Certificate.lean`. Its last two theorems check the polynomial identities used below.

## Counting by digit length

In the first family put $b=v+s+1$ with $s\ge0$. The length is $2a+4+4s+5v$. In the second put $t=u+w$. The length is $5u+3w$, with $u,w\ge0$ and $(u,w)\ne(0,0)$. The third family has length $4t+2$. Adding the contribution $x$ for zero gives

$$
x+\frac{x^6}{(1-x^2)(1-x^4)(1-x^5)}
  +\frac{1}{(1-x^3)(1-x^5)}-1
  +\frac{x^6}{1-x^4}.
$$

Combining these fractions gives the stated generating function. Since the numerator has degree 15, comparing coefficients for $n>15$ gives precisely Wu’s recurrence

$$
\begin{aligned}
a(n)={}&-a(n-1)+a(n-3)+2a(n-4)+2a(n-5)+a(n-6)\\
&-a(n-7)-2a(n-8)-2a(n-9)-a(n-10)+a(n-12)+a(n-13).
\end{aligned}
$$
