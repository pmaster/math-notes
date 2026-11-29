# Square arrays with block sums 26, 29 and 30

R. H. Hardin asked for the number of square arrays of nonnegative square numbers in which each consecutive two-by-two block has sum $s$. In 2012 Václav Kotěšovec gave empirical generating functions for $s=26,29,30$. Here are proofs of all three, including his closed forms for 26 and 30. The method extends the transfer argument for sum 27. [A159226](https://oeis.org/A159226) · [A159228](https://oeis.org/A159228) · [A159229](https://oeis.org/A159229) · [Sum 27](../square-arrays-sum-27)

Let $N_s(n)$ be the number of arrays, and write $a_s(n)=N_s(n)/d_s$, where $d_{26}=1$, $d_{29}=12$ and $d_{30}=16$. Define $v_k=(1,2^k,4^k,8^k)$. For every $k\ge1$, the dot products of $v_k$ with the two rows below give $a_s(2k)$ and $a_s(2k+1)$.

| Block sum | Even side | Odd side |
|---|---|---|
| 26 | $(-6,-28,18,4)$ | $(-6,-42,38,12)$ |
| 29 | $(-1/3,-7/3,4/3,1/3)$ | $(-1/3,-7/2,17/6,1)$ |
| 30 | $(-3,0,1,1/4)$ | $(-3,0,2,3/4)$ |

### Counting the arrays

Fix $s$, and let $D$ be the squares from 0 through $s$. In two successive rows the vertical pair sums alternate between $t$ and $s-t$, because each pair of consecutive columns contributes exactly $s$. Thus an array specifies one letter $t$ for each successive pair of rows, obtained from the first column.

For a fixed letter sequence, track the possible last entries of one odd column and one even column as a pair $(A,B)$ of subsets of $D$. Begin at $(D,D)$. Reading $t$ gives

$$
(A,B)\longmapsto\bigl((t-A)\cap D,\;(s-t-B)\cap D\bigr).
$$

Discard a transition if either set is empty. Each possible last value determines its entire column uniquely by running the letters backwards. Columns can be chosen independently. For a square of side $n$, a word of length $n-1$ ending at $(A,B)$ therefore gives $|A|^{\lceil n/2\rceil}|B|^{\lfloor n/2\rfloor}$ arrays. Different words give disjoint sets of arrays.

Let $T$ be the integer matrix whose entry for two states counts the letters giving that transition. Let $e$ select the start state, and let $v_{a,b}$ be the indicator vector of the states whose two sets have sizes $a,b$. In each of the three graphs no transition returns to the start, as the verifier checks. We may sum over size pairs of the remaining reachable states. At side $2k$, the contribution of size pair $(a,b)$ is

$$
(ab)\, eT\, \bigl((ab)T^2\bigr)^{k-1}v_{a,b}.
$$

At side $2k+1$ it is $a(ab)\,eT^2\bigl((ab)T^2\bigr)^{k-1}v_{a,b}$. These are raw counts.

### Why the finite checks suffice

Suppose $T$ has $m$ states and there are $h$ possible terminal size pairs. Each parity subsequence is a matrix coefficient of the direct sum of the $h$ matrices $(ab)T^2$. Subtract the claimed parity formula multiplied by $d_s$. Its four exponential terms can be represented by the diagonal matrix with entries $1,2,4,8$. The difference is therefore a matrix coefficient in dimension $mh+4$. By Cayley–Hamilton, it satisfies a monic recurrence of order $mh+4$ starting at $k=1$. Verifying that many successive zeros proves equality for every $k\ge1$.

| $s$ | Reachable states $m$ | Terminal size pairs $h$ | Required $k$ values per parity | Raw counts at sides 2, 3, 4 |
|---|---:|---:|---:|---|
| 26 | 41 | 6 | 250 | 42, 158, 426 |
| 29 | 38 | 6 | 232 | 36, 144, 396 |
| 30 | 33 | 4 | 136 | 48, 176, 464 |

The verifier constructs each complete graph and performs every required comparison over the rationals. As an independent check of the encoding, it enumerates every top row and left column for sides 2 through 4 and reconstructs each remaining entry from the other three in its block. [Counting verifier](verify.py)

If the even and odd rows have coefficients $u_r,v_r$, summing the two subsequences gives the ordinary generating function

$$
\sum_{r\in\{1,2,4,8\}}\frac{r x^2(u_r+v_rx)}{1-rx^2}.
$$

Exact polynomial cross-multiplication identifies these expressions with the three OEIS generating functions. Separating even and odd exponents in Kotěšovec's expressions for 26 and 30 gives the corresponding table rows. Run `python verify.py` and `python series.py` with standard Python. [Polynomial identities](series.py)
