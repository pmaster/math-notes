# The 49th term disproves a divisor conjecture for A330070

J. Stauduhar defined A330070 in 2019. Starting with an empty list, take the least integer greater than one that is neither a multiple of an earlier term nor a sum of distinct earlier terms. Stauduhar conjectured that every composite term above 25 has two or six divisors strictly between one and itself. The next term after the 48 listed by Rémy Sigrist and Giovanni Resta is a counterexample. [OEIS entry](https://oeis.org/A330070), [table of the first 48 terms](https://oeis.org/A330070/b330070.txt)

The last five terms of the calculation are

| Index | Term |
|---:|---:|
| 45 | 51,550,630,699 |
| 46 | 103,284,111,653 |
| 47 | 104,537,939,563 |
| 48 | 207,665,323,147 |
| 49 | 415,343,706,545 |

Term 49 equals $5\cdot503\cdot1069\cdot154487$. All four factors are distinct primes, as trial division through the square root verifies. Choosing a subset of the four primes gives all 16 divisors, of which 14 are strictly between one and the term.

To verify the greedy minimum, let $S$ be the set of sums of subsets of the current list. Initially $S=\{0\}$. After appending $t$ it becomes $S\cup(t+S)$, according as a subset omits or contains the new term. Represent $S$ by its disjoint maximal intervals of consecutive integers. Its translated intervals are already sorted, so one merge and a pass joining overlapping or adjacent intervals gives the next exact representation.

At each step, start at 2. Skip every represented interval. For every integer encountered in a gap, check for divisibility by every earlier term. The first integer that passes is the minimum in Stauduhar's definition. The program checks every step from the empty list. Immediately before choosing term 49 there are 9,473 intervals. Each of the 9,472 internal gaps consists of a single integer.

Run the following commands with Python 3 in this directory. Both programs use only the standard library.

~~~text
python verify.py
python verify_holes.py
~~~

The second program starts from the complementary set of missing sums in $[0,T]$, where $T$ is the sum of the current terms. It checks the same 49 minima independently. In the overlap of $[0,T]$ and $[t,T+t]$, a sum is missing precisely when both it and its translate back by $t$ were missing before. The first 48 computed terms agree with the published table.
