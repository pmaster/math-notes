# The maximum number of distinct palindromic subsequences of a binary word

Peter Master with OpenAI Codex, November 28, 2026.

Let $a(n)$ be the largest number of distinct nonempty palindromes obtainable by deleting letters from a binary word of length $n$. With $F_0=0$ and $F_1=1$, we obtain

$$
a(2k)=2F_{k+3}-4,\qquad a(2k+1)=F_{k+5}-4.
$$

Thus the five-term recurrence suggested for A306473 holds for the stated word statistic, and its correct generating function is

$$
\sum_{n\ge0}a(n)x^n=\frac{x+x^2+x^3+x^4}{(1-x)(1-x^2-x^4)} .
$$

The first terms are $0,1,2,4,6,9,12,17,22,30,38$. Mahalingam and Pandoh (2021) published every binary maximum from length two through ten in Table 4. Their Tables 1 and 2 give words attaining the maxima at lengths three through six. At length four, for instance, the word $0110$ contains $00$ as well as the five palindromes listed in the OEIS example. Proposition 4.17 gives an upper bound of 18 at length seven, where Table 4 records 17. The result proved below is the exact maximum for every length over a fixed binary alphabet. [OEIS A306473](https://oeis.org/A306473) · [Mahalingam and Pandoh, Tables 1, 2 and 4 and Proposition 4.17](https://arxiv.org/pdf/2108.02729) · [Unrestricted-alphabet result](https://www.trureturing.org/research/mahalingam-pandoh-2021-scattered-palindrome-maximum/)

### Counting by the outer letter

The prior unrestricted-alphabet proof uses the decomposition by outer letters and a convexity bound for the gaps between endpoints. We use those ideas with two letters and give binary words attaining the sharper bound at every length. [Earlier formal proof](https://github.com/the-omega-institute/trureturing/blob/7dad046f132db52731f2b074f9f1979c6592244e/D5/S1/Words/Palindromes/ScatteredPalindromeMaximum.lean)

Let $P(w)$ include the empty palindrome. For each letter $c$ occurring in $w$, there is the singleton $c$. If $c$ occurs at least twice, the longer palindromes starting with $c$ are exactly the strings $cvc$ where $v$ is any palindrome in the substring strictly between the first and last $c$. Every occurrence can move its outer letters to these two extremes. Different $v$ give different strings. This partitions all palindromes.

Define $B_0=1,B_1=2,B_2=3,B_3=5$ and $B_n=3+B_{n-2}+B_{n-4}$ for $n\ge4$. Direct substitution in this recurrence gives

$$
B_{2k}=2F_{k+3}-3,\qquad B_{2k+1}=F_{k+5}-3.
$$

In particular $B_{2k+1}-B_{2k}=B_{2k+2}-B_{2k+1}=F_{k+2}$. Thus $B_n$ is increasing and its successive differences are nondecreasing.

We claim $P(w)\le B_n$ whenever $|w|=n$. For the four base lengths, the maxima including the empty string are $1,2,3,5$ by inspection. Suppose $n\ge4$ and use induction on length. If the endpoints agree, the interior for their letter has length $n-2$. The other letter, if repeated, has interior length at most $n-4$. Allowing two singletons and the empty string bounds $P(w)$ by $3+B_{n-2}+B_{n-4}$. If the endpoints differ, each repeated letter has interior length at most $n-3$. Thus

$$
P(w)\le3+2B_{n-3}\le3+B_{n-2}+B_{n-4}=B_n,
$$

where the middle inequality is convexity of $B$. A missing or unrepeated letter can only reduce these upper bounds.

### Words attaining the bound

Use $W_1=0,W_2=11,W_3=010,W_4=0110$. Each word attains the corresponding $B_n$, has equal endpoints, and $W_3,W_4$ have interiors $1,11$ attaining $B_1,B_2$. For $n\ge5$, form $W_n$ by wrapping $W_{n-2}$ in two copies of the letter opposite its endpoints. The new outer letter contributes an interior $W_{n-2}$, while the other letter has as its interior the word obtained by stripping the endpoints of $W_{n-2}$. That latter word attains $B_{n-4}$ by construction, including the two base cases. Both letters are repeated. The outer-letter count is therefore exactly $3+B_{n-2}+B_{n-4}$. This gives equality for all lengths, hence $a(n)=B_n-1$.

For $n\ge4$ the nonempty count satisfies $a(n)=4+a(n-2)+a(n-4)$. Taking first differences gives the homogeneous recurrence with lags one through five for $n\ge5$. Multiplying the series by $(1-x)(1-x^2-x^4)$ and using the initial values gives the displayed numerator.
