# Where the water-retention recurrence starts

Peter Master with OpenAI Codex, November 28, 2026.

Craig Knecht's number-square sequence records the least volume of a moat surrounding a largest island. In 2018 Colin Barker proposed a generating function, a quadratic formula, and a third-order recurrence. The recurrence is false at three indices in its stated range. [OEIS A286430](https://oeis.org/A286430)

With the published offset zero, the entries from index zero to six are $0,0,0,0,36,78,136$. The five-by-five example is index four. Its eight wet cells are at heights $1$ through $8$ and the spillway has height $9$. The retained volume is $\sum_{j=1}^8(9-j)=36$. In any eight-cell lake at one integer level with distinct integer heights, the positive depths are distinct, so their sum is at least $1+\cdots+8=36$. The drawing supplies the extremal configuration for this first positive entry. [Knecht's examples](https://oeis.org/A286430/a286430.png) · [Five-by-five extremal values](https://oeis.org/A286430/a286430_2.png)

Define $R(n)=a(n)-3a(n-1)+3a(n-2)-a(n-3)$. The proposed recurrence says $R(n)=0$ for every $n>2$. Using the displayed entries gives

| $n$ | $a(n)$ | Value predicted from the previous three entries | $R(n)$ |
|---:|---:|---:|---:|
| 4 | 36 | 0 | 36 |
| 5 | 78 | 108 | −30 |
| 6 | 136 | 126 | 10 |

At $n=4$ the three preceding values are zero, so a positive entry already refutes the universal assertion. There is also a direct check independent of the numerical table. Multiplying the proposed generating function by $(1-x)^3$ gives $36x^4-30x^5+10x^6$. Its coefficient of $x^n$ is precisely $R(n)$ for $n\ge3$. Thus the recurrence compatible with that generating function holds for $n\ge7$. The same range follows from the proposed quadratic for $n\ge4$, since four consecutive values of a quadratic have zero third difference. These last two deductions are implications of the formulas. The three counterexamples use only the published starting values.
