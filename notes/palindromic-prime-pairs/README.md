# Digits in palindromic prime pairs

Peter Master with OpenAI Codex

Let $p,q$ be decimal palindromic primes with no digit 1 such that $pq$ is also a palindrome. Both factors use only the digits $0,2,3,4$. Each is either 2 or starts and ends with 3. Conversely, every palindromic prime using those four digits forms such a pair with 2. Consequently there are finitely many qualifying pairs if and only if there are finitely many palindromic primes on this alphabet. This proves the two digit restrictions asked about by Mathphile. The finiteness question remains open. [Original questions and examples](https://math.stackexchange.com/questions/3198101/).

Write a positive integer with $m$ digits as $10^{m-1}s$, where $1\le s<10$. A prime palindrome different from 2 and 5 that avoids 1 starts and ends in 3, 7, or 9. The products of 5 with 2 and 5 are 10 and 25. Its products with the remaining candidates end in 5, but their leading significands lie in $[1.5,2)$, $[3.5,4)$, or $[4.5,5)$, so they begin with 1, 3 or 4.

For a pair containing 2, the product with 2 works. If its partner begins with 7 or 9, the product begins with 1 and ends with 4 or 8. A partner beginning with 3 gives a product with exactly as many digits as the partner. For the other pairs, use the unnormalized product of the two significands. The following intervals exclude every pair except one by comparing the leading digit with the last digit.

| Leading digits | Significand product | Last digit |
|---|---|---|
| 3, 7 | [21, 32) | 1 |
| 3, 9 | [27, 40) | 7 |
| 7, 7 | [49, 64) | 9 |
| 7, 9 | [63, 80) | 3 |
| 9, 9 | [81, 100) | 1 |

For 3 and 3 the interval is $[9,16)$, and the last digit is 9. The significand product must therefore be less than 10. In all surviving cases the product has exactly $m+n-1$ digits if the factors have $m,n$ digits.

Let $d=m+n-2$. The raw digit convolution $c_0,\ldots,c_d$, with the units at index 0, is symmetric because each factor has symmetric digits. The actual product digits $a_i$ and nonnegative carries $u_i$ satisfy

$$c_i+u_i=a_i+10u_{i+1},\qquad u_0=u_{d+1}=0.$$

Suppose $u_i=u_{d+1-i}=0$, starting with $i=0$. At the upper index $d-i$, the equality gives $c_i+u_{d-i}=a_{d-i}\le9$. Thus $c_i\le9$, and the equation at the lower index gives $a_i=c_i$ and $u_{i+1}=0$. Since $a_{d-i}=a_i$, it also gives $u_{d-i}=0$. Induction from the ends proves every carry zero.

Each digit $e$ in either factor contributes at least $2e$ to a convolution coefficient when multiplied by the other factor's units digit. Every coefficient is at most 9, so $e\le4$. The hypotheses exclude 1. Conversely, doubling any palindromic prime on the four-digit alphabet is carry-free, so its double is itself palindromic. The equivalence follows because every such prime occurs in a qualifying pair, and finitely many such primes give finitely many pairs.

The same conclusions hold if the primes are required to be distinct. Each prime on the alphabet other than 2 can still be paired with 2, and 2 occurs in the pair $(2,3)$.

In the original discussion, kccu observed the implication from the digit restriction to the leading digit. Nickgard suggested proving that the multiplication is carry-free and noted the connection to finiteness. Ezerman, Meyer and Solé study the relation between reversal and carry-free multiplication more generally. [Source discussion](https://math.stackexchange.com/questions/3198101/) and [On Polynomial Pairs of Integers](https://arxiv.org/abs/1210.7593).

An independent finite check finds 70 palindromic primes without 1 below one million. Nine unordered pairs, including repeated factors, have palindromic products. Their six distinct factors are exactly the primes below that bound on the four-digit alphabet. [Python check](check.py).
