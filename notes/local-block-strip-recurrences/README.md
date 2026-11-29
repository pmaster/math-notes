# Recurrences for arrays with a local block condition

R. H. Hardin tabulated the following 27 strip counts and gave an empirical recurrence for each. We prove those recurrences for every index beyond their order. Several entries also give an empirical rational generating function by Colin Barker. The same calculation verifies each such function. The seven lines below group the separately published sequences by block condition.

The arrays have $n+1$ rows and the indicated number of columns. Each condition applies to every consecutive two-by-two block. For an alphabet of size $q$, its entries are the integers from 0 to $q-1$.

| Condition | $q$ | Widths, in order | OEIS entries, in the same order |
|---|---:|---|---|
| Exactly three different entries | 4 | 3, 4, 5 | [A183587](https://oeis.org/A183587), [A183588](https://oeis.org/A183588), [A183589](https://oeis.org/A183589) |
| Nonzero determinant | 4 | 3, 4, 5 | [A183703](https://oeis.org/A183703), [A183704](https://oeis.org/A183704), [A183705](https://oeis.org/A183705) |
| Zero determinant | 2 | 4, 5, 6, 7, 8 | [A184680](https://oeis.org/A184680), [A184681](https://oeis.org/A184681), [A184682](https://oeis.org/A184682), [A184683](https://oeis.org/A184683), [A184684](https://oeis.org/A184684) |
| The two entries on at least one diagonal agree | 3 | 4, 5, 6, 7, 8 | [A203830](https://oeis.org/A203830), [A203831](https://oeis.org/A203831), [A203832](https://oeis.org/A203832), [A203833](https://oeis.org/A203833), [A203834](https://oeis.org/A203834) |
| The squared differences across the four edges sum to 2 | 3 | 3, 4, 5, 6 | [A233638](https://oeis.org/A233638), [A233639](https://oeis.org/A233639), [A233640](https://oeis.org/A233640), [A233641](https://oeis.org/A233641) |
| Block sum in $\{3,6,9\}$ | 4 | 3, 4, 5 | [A251294](https://oeis.org/A251294), [A251295](https://oeis.org/A251295), [A251296](https://oeis.org/A251296) |
| Block sum in $\{2,4,6\}$ | 3 | 3, 4, 5, 6 | [A251329](https://oeis.org/A251329), [A251330](https://oeis.org/A251330), [A251331](https://oeis.org/A251331), [A251332](https://oeis.org/A251332) |

The three sequences in the first line divide the raw count by 24. Permuting the four symbols acts freely on these arrays. Every block uses at least three symbols, so a permutation fixing an array fixes at least three symbols and must be the identity.

The transfer-matrix argument below also appears in a previous Lean proof for the width-three binary singular-block problem. The singular-block entries treated here begin at width four. [Width-three proof for A184679](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a184679.lean)

### Proof

Fix the width $w$ and a local condition. Index the rows of a matrix $T$ by the $q^w$ possible array rows. For a pair $u,v$, put $T_{uv}=1$ if all $w-1$ blocks between them satisfy the condition, and put $T_{uv}=0$ otherwise. Let $v_0$ be the all-ones column and set $v_{n+1}=Tv_n$. Then $v_n(u)$ counts the arrays with $n+1$ rows whose top row is $u$. This holds at $n=0$ because a one-row array is specified by its top row. For the induction, choose a compatible second row and append any valid array beginning there.

Suppose an OEIS entry proposes the coefficients $c_1,\ldots,c_r$, in the convention $a_n=\sum_{j=1}^r c_j a_{n-j}$. For each of the rows $u$, the finite check is exactly

$$
v_{r+1}(u)=\sum_{j=1}^r c_j v_{r+1-j}(u).
$$

Multiplying this vector identity by $T^{n-r-1}$ and summing its coordinates proves the recurrence for every $n\ge r+1$. A constant division of the count cancels on both sides. The test builds the matrix from the block condition itself, then checks the equality for every possible top row.

For example, [A184680](https://oeis.org/A184680) counts width-four binary arrays with zero block determinants. There are 16 possible top rows. The identity is $v_6=7v_5+2v_4-40v_3+24v_2+16v_1$. The resulting counts start $76,544,3360,21968$. At the other end of the order range, [A251332](https://oeis.org/A251332) has order 77 and uses 729 top rows. Hardin recorded its coefficients in a separate attachment. [Order-77 recurrence](https://oeis.org/A251332/a251332.txt)

For entries with a proposed generating function, the verifier also forms $D(x)=1-\sum_{j=1}^r c_jx^j$. The recurrence implies that $D(x)\sum_{n\ge1}a_nx^n$ is a polynomial of degree at most $r$. Its coefficients come from the first $r$ counts. The verifier multiplies out to compare the resulting rational function with Barker's formula.

Run `python verify.py` with standard Python. An independent checker, `python check_initial.py`, builds arrays column by column and reproduces all 108 published initial terms across these entries. The case file lists every recurrence in the order $c_1,\ldots,c_r$. Polynomial coefficient lists run from the constant term upwards. [Recurrence verifier](verify.py) · [Independent enumeration](check_initial.py) · [Exact coefficients](cases.json)
