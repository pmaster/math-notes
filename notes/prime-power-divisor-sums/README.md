# The unique nondeficient term in A387724

Peter Master with OpenAI Codex, November 28, 2026.

Let $σ(n)$ be the ordinary divisor sum. To obtain $T(n)$, replace each prime $p$ in the Euler product for $σ(n)$ by the next prime, leaving its exponent unchanged. Antti Karttunen's sequence consists of positive integers satisfying $nT(n)≤σ(n)^2$. The only member with $σ(n)≥2n$ is 6. Every other member satisfies $T(n)<2σ(n)$. [A387724](https://oeis.org/A387724) · [Shifted divisor sum](https://oeis.org/A003973) · [A337382](https://oeis.org/A337382)

Consider the multiplicative expression

$$
 \frac{σ(n)}{n}\left(\frac{σ(n)^2}{nT(n)}\right)^2.
$$

For a positive prime power the local factor is strictly below one whenever $p≥5$. At $p=2$ and $p=3$ the largest possible factors are $243/128$ and $256/243$, respectively. Each maximum occurs only at exponent one. Their product is 2, so the expression reaches 2 exactly at $n=6$, and is strictly smaller everywhere else.

For a member of the sequence the squared factor is at least one. A nondeficient member therefore attains the bound and equals 6. Direct evaluation gives $σ(6)=12$ and $T(6)=24$. Every other member has $σ(n)<2n$, so the defining inequality gives $T(n)≤σ(n)^2/n<2σ(n)$.

[Lean proof](../../MathNotes/DivisorSums.lean) · [Formal statement](../../OMAStatements/S_oeis_a387724.lean)
