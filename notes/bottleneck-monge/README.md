# Two generating functions and two counterexamples for bottleneck-Monge matrices

Peter Master, with OpenAI Codex. November 28, 2026.

A070056 and A070057 describe Boolean matrices satisfying the bottleneck-Monge inequality. Their tables use a recurrence given by Pascal Préa and corrected by Nathaniel Johnston. The two definitions disagree. Colin Barker's September 2017 generating functions are **correct for the recurrence**. For the printed matrix inequality, **both fail already at two columns**. [Eight rows](https://oeis.org/A070056), [nine rows](https://oeis.org/A070057), [parent recurrence](https://oeis.org/A070050).

| Rows | Matrices satisfying the inequality, two columns | Tabulated value and proposed coefficient |
|---:|---:|---:|
| 8 | 4,096 | 3,327 |
| 9 | 9,728 | 7,935 |

The discrepancy begins in the two-row parent. Among the sixteen $2\times 2$ Boolean matrices the inequality excludes precisely the three with both diagonal entries zero and at least one off-diagonal entry one. The tabulated count is twelve. The matrix with zeros on the other diagonal and ones on the main diagonal satisfies the inequality and explains the extra case.

## Classifying the zero columns

The defining inequality says that zeros at the northwest and southeast corners of any rectangle force zeros at its other two corners. Delete any rows and columns containing no zeros. This does not affect the property. Suppose $p$ rows survive, in their original order.

In each surviving column the zeros form an interval. Indeed, take two zeros in one column separated by a row $i$. Row $i$ has a zero somewhere. If that zero is to the right, use the upper of the two original zeros to complete a rectangle. If it is to the left, use the lower one. Either way the original column has a zero in row $i$. Both endpoints of these intervals are weakly decreasing as one goes from left to right. A strict increase in the lower endpoint or a strict increase in the upper endpoint would force a zero beyond that endpoint by the rectangle rule. Conversely two ordered intervals whose endpoints are weakly decreasing obey the rectangle rule.

The intervals must cover all $p$ rows. Thus the first upper endpoint is $p$, the final lower endpoint is $1$, and a step from $[l,h]$ to $[a,b]$ allows $b\ge l-1$. Necessity follows since no interval before or after this step can fill a gap. Sufficiency follows by induction on the number of intervals. When $b=l-1$ the two intervals touch without sharing a row.

## What the tabulated recurrence counts

The recurrence instead counts interval lists with the additional restriction $b\ge l$ at every step. To see this directly, transpose the compressed array and reverse the coordinate along its rows of intervals, so their endpoints now increase. Let $T(p,n,i)$ count the resulting $p$ intervals on $[1,n]$ with first lower endpoint $1$, final upper endpoint $n$, final lower endpoint $i$, and overlapping successive intervals. For $p=1$ the sole interval is $[1,n]$, giving $T(1,n,i)=\mathbf1_{i=1}$. If the last interval of a list of length $p-1$ is $[k,j]$, adjoining $[i,n]$ is possible exactly when $k\le i\le j\le n$. This gives

$$
T(p,n,i)=\sum_{j=i}^{n}\sum_{k=1}^{i}T(p-1,j,k).
$$

Summing over $i$ and choosing the original positions of the active rows and columns gives precisely the binomial sums of A070050, including the single all-ones matrix. The overlap condition is symmetric under transposition here: in a compressed array the zero cells form a union of intervals in both directions, and overlap between every pair of consecutive lines is equivalent to edge connectivity of their union. This permits counting by columns even though the source recurrence appends rows.

## Computing the whole generating series

Fix $r$ original rows. Compress repetitions of identical consecutive nonempty columns to one interval per run. Let $c_h$ count the resulting strict chains of $h$ intervals, summed over the $\binom rp$ choices for the active rows. Their length is at most $2p-1$, since each strict step decreases the sum of the two endpoints. To calculate $c_h$, start one chain at each $[l,p]$, advance by each permitted strict interval step, and count a chain at length $h$ whenever its final lower endpoint is $1$.

For a selected chain restore its positive run lengths and insert any number of all-ones columns. Equivalently choose $s$ nonempty positions among $N$ and a composition of $s$ into $h$ positive parts. Summing $\binom Ns\binom{s-1}{h-1}x^N$ gives $(1-x)^{-1}(x/(1-2x))^h$. The all-ones matrix contributes $x/(1-x)$ when $N$ starts at one. Both exact models therefore have generating function

$$
\frac{x}{1-x}+\frac1{1-x}\sum_{h=1}^{2r-1}c_h\left(\frac{x}{1-2x}\right)^h .
$$

With overlap required, expansion over $(1-x)(1-2x)^{2r-1}$ gives Barker's stated numerator coefficient by coefficient, for both $r=8$ and $r=9$. With touching allowed it gives the larger counts in the table. [verify.py](verify.py) checks both full numerator identities and independently enumerates every Boolean matrix at the two counterexample dimensions. Run it with Python 3 and SymPy.

[EightRows.lean](EightRows.lean) and [NineRows.lean](NineRows.lean) give independent kernel checks of the two matrix counts and the nonzero residuals. Each counts rows successively. After a row is chosen, the mask of permissible later rows is intersected with the set compatible with that row in every pair of columns. The empty suffix has one completion. Induction on the number of remaining rows proves that this procedure enforces every rectangle inequality exactly once for each pair of rows.
