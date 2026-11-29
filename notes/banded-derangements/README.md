# Minimal recurrence orders for banded derangements

Peter Master with OpenAI Codex, November 28, 2026

Let $a_k(n)$ count the permutations $\pi$ of $[n]$ with $1\leq |\pi(i)-i|\leq k$ for every $i$, including the empty permutation for $n=0$. The least order of a homogeneous constant-coefficient linear recurrence for $a_k$ is **1780, 6563, and 24566** at widths $k=7,8,9$, respectively. These are three conjectures of Václav Kotěšovec dated July 7, 2015. The recurrence holds from the beginning in each case, and even an eventual recurrence needs the stated order. The conjecture for arbitrary $k$ remains open. [A259780](https://oeis.org/A259780) · [A259781](https://oeis.org/A259781) · [A259782](https://oeis.org/A259782) · [A259776](https://oeis.org/A259776)

## The upper bound and its sources

The banded derangement count is the permanent of the matrix with entry $1$ when $1\leq |i-j|\leq k$ and $0$ elsewhere. Baltić gives a transfer method for permutations with prescribed forbidden displacements. Kløve treats the related displacement bound that permits fixed points. For an arbitrary symmetric banded Toeplitz permanent, Theorem 5.2 of Alekseyev and Khomovsky gives the upper bound

$$D_k=\frac{\binom{2k}{k}+2^k}{2}.$$

Their paper proves generic sharpness at width two and leaves higher-width generic minimality open. The issue for the three sequences here is whether their particular zero-one specialization attains the bound. [Baltić, 2010](https://pefmath.etf.bg.ac.rs/vol4num1/AADM-Vol4-No1-119-135.pdf) · [Kløve, 2009](https://doi.org/10.37236/193) · [Alekseyev and Khomovsky, Theorem 5.2](https://arxiv.org/html/2609.23224v1#S5)

Here is the upper bound in a form that also produces the data for the lower bound. Construct a partial matching by revealing row $s$ and column $s$ together for $s=1,2,\ldots$. Record the sets $A,B$ of as-yet-unmatched old rows and columns, respectively. Only the last $k$ positions can be waiting. Both sets have the same cardinality, since every old edge matches one old row to one old column. At the next step, the new column either matches one row in $A$ or stays unmatched. Independently the new row either matches one column in $B$ or stays unmatched. A waiting vertex at distance exactly $k$ from the new position must be matched now. The new row and the new column cannot match each other.

Every matching gives a unique history, because each edge is chosen at the arrival of its later endpoint. Starting and ending at the empty pair therefore counts the required permutations exactly. Swapping rows and columns exchanges $A$ and $B$ and preserves the transitions, including their multiplicities. The quotient by this involution has

$$\sum_{j=0}^k\frac{\binom{k}{j}^2+\binom{k}{j}}{2}=D_k$$

states. Write $T$ for its integer transition matrix, recording outgoing transitions from one representative to each orbit, and $e$ for the empty state. Then $a_k(n)=e^{\mathsf T}T^n e$. Cayley–Hamilton gives an integer recurrence of order $D_k$ for every $n\geq0$. The adjugate formula gives

$$A_k(x)=\sum_{n\geq0}a_k(n)x^n=\frac{U(x)}{V(x)},\qquad
 \deg U<D_k,\quad \deg V\leq D_k,\quad V(0)=1,$$

with $U,V\in\mathbb Z[x]$, by taking $V(x)=\det(I-xT)$.

## A certificate for the lower bound

Work modulo the prime $p=65521$. For each width set $D=D_k$. Compute $S(x)=\sum_{n=0}^{2D-1}a_k(n)x^n$ over $\mathbb F_p$ by iterating the matching transfer. The [verifier](verify.cjs) constructs candidate polynomials $P,Q$ by the Berlekamp–Massey algorithm. It then checks each coefficient in $Q(x)S(x)\equiv P(x)\pmod{x^{2D}}$, confirms $Q(0)=1$ and $\deg P<D$, and uses the Euclidean algorithm to check $\gcd(P,Q)=1$. Its final check is $\deg Q=D$. The proof uses these checks alone.

| Width | $D$ | Terms checked | $\deg P$ | $\deg Q$ | Leading coefficient of $Q$ mod 65521 |
|---:|---:|---:|---:|---:|---:|
| 7 | 1,780 | 3,560 | 1,766 | 1,780 | 1 |
| 8 | 6,563 | 13,126 | 6,547 | 6,563 | 65,520 |
| 9 | 24,566 | 49,132 | 24,548 | 24,566 | 65,520 |

Reduce $U,V$ modulo $p$. The polynomial $Q U-P V$ is divisible by $x^{2D}$ and has degree at most $2D-1$. Hence it vanishes identically. This proves that $P/Q$ is the reduced fraction of the entire generating series over $\mathbb F_p$.

Now suppose an eventual rational recurrence of order $r<D$ existed. Its coefficients give a nonzero integer polynomial $H$ of degree at most $r$ with $H A_k$ a polynomial. Choose $H$ primitive by clearing denominators and dividing by its content. The coefficients of $H A_k$ are integers because those of $A_k$ are. Reduction modulo $p$ leaves $H$ nonzero, so coprimality of $P,Q$ implies $Q$ divides the reduction of $H$. This contradicts $\deg Q=D>r$. The same lower bound applies to complex recurrence coefficients: after normalizing the leading coefficient to one, the equations for the remaining coefficients form a rational linear system. A finite set of its augmented rows spans all the rows, so consistency over $\mathbb C$ implies consistency over $\mathbb Q$.

One consequence is that the upper bound for symmetric banded Toeplitz permanents is generically sharp at these three widths. Indeed, the $D$-dimensional transfer has scalar sequence of minimal order $D$ at the displayed specialization. The first $D$ vectors $e,Te,\ldots,T^{D-1}e$ must span, since an earlier dependence would give a shorter scalar recurrence. The same applies to the transposed transfer. The leading $D$-by-$D$ Hankel matrix is the product of these two invertible matrices (one transposed), so its determinant is nonzero. With the diagonals regarded as variables this determinant is a polynomial. Moreover, the degree calculation forces the leading coefficient of the characteristic denominator to be nonzero at the specialization. On the nonempty Zariski-open set where both determinants stay nonzero, the transfer is invertible and every shifted Hankel matrix of this size is invertible too.

## Reproduction

Run the two commands with Node.js. Both use only its standard library.

~~~sh
node verify.cjs 7 8 9
node verify_rows.cjs 7 8 9
~~~

The [second program](verify_rows.cjs) constructs each permutation one row at a time, independently of the row-and-column matching transfer. Its state records occupied columns in the moving window from $i-k$ through $i+k-1$ before placing row $i$. It must fill column $i-k$ if that column is free. Otherwise it can take any free column through $i+k$ except $i$ itself. The initial and final masks occupy the leftmost $k$ positions, which imposes both finite endpoints. The two programs print the same SHA-256 digest of all $2D$ residues for each width. The digest is for comparing the independent enumerations. The polynomial arithmetic establishes minimality. The [checked output](checks.json) records the degrees and both sets of digests.
