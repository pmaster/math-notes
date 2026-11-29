# Exactly one marked point in a 132-avoiding permutation

Peter Master, with OpenAI Codex assistance, 29 November 2026

Fix $k\geq 1$. Mark an entry of a permutation when at least $k$ smaller entries occur to its left. Let $B_k(t)$ count 132-avoiding permutations with exactly one mark, by length. For $P_k(t)=\sum_{i=0}^{k-1} C_i t^i$, where $C_i$ is the $i$th Catalan number, we obtain

$$B_k(t)=\frac{t(1-P_k(t)+tP_k(t)^2)}{(1-tP_k(t))^3}.$$

For $k=3$ this proves Colin Barker's empirical generating function (2013) and Harvey P. Dale's recurrence conjecture (2021). Kitaev, Remmel and Tiefenbruck had proved the bivariate generating function and provided the recurrence from which we extract the coefficient of the marking variable. Their discussion following Theorem 11 asks how to obtain a simple formula for this coefficient. [OEIS A212339](https://oeis.org/A212339), [Kitaev, Remmel and Tiefenbruck, §4, equations (15)–(18)](https://arxiv.org/abs/1201.6243)

## The maximum decomposition

Write a nonempty permutation as $L\,n\,R$. Every entry of $L$ exceeds every entry of $R$, since a smaller entry on the left together with $n$ and a larger entry on the right would form a 132 pattern. Conversely, specifying 132-avoiding permutations for the two factors and their lengths determines a unique permutation. Each entry in either factor has exactly the same number of earlier smaller entries as it had in the standardized factor. The maximum is marked precisely when $|L|\geq k$.

Let $A(t)$ count the permutations with no marks, including the empty permutation. Write $B=B_k$ and $P=P_k$. A left factor of length less than $k$ has no marks and has generating polynomial $P$. For a permutation with no marks the maximum must have a short left factor, which gives $A=1+tPA$. For exactly one mark there are two possibilities. An unmarked maximum has a short left factor and forces the unique mark into the right factor. A marked maximum requires a long unmarked left factor and an unmarked right factor. Thus

$$B=tPB+t(A-P)A.$$

Since $1-tP$ has constant coefficient one we may invert it in the formal power series ring. Substitution of $A=1/(1-tP)$ gives the claimed formula. In particular, an explicit finite expression for its coefficient at $n\geq1$ is

$$[t^{n-1}]\,(1-P+tP^2)\sum_{j=0}^{n-1}\binom{j+2}{2}t^jP^j.$$

## The threshold three

Here $P=1+t+2t^2$, so

$$B_3(t)=\frac{t^4(5+4t+4t^2)}{(1-2t)^3(1+t+t^2)^3}.$$

If $b_n=[t^n]B_3(t)$ and $b_j=0$ for negative $j$, comparison of coefficients gives, for $n\geq7$,

$$b_n=3b_{n-1}+b_{n-3}-12b_{n-4}-3b_{n-5}+b_{n-6}+18b_{n-7}+12b_{n-8}+8b_{n-9}.$$

The first five nonzero terms, beginning at $n=4$, are $5,19,61,188,523$. The polynomial at $t^8$ in the original paper gives $523$; a subsequent list in that paper transposes two digits to give $532$.

[Proof.lean](Proof.lean) proves the formal power series identity for $k=3$, starting with the zero-mark and one-mark recursions from equation (15). The maximum decomposition above identifies those recursions with permutation counts. [verify.py](verify.py) independently checks the rational functions against direct permutation counts for lengths zero to eight and the proposed recurrence through length 45. It requires Python 3 and its standard library.
