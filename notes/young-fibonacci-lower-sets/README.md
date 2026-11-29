# Lower sets of the Young–Fibonacci lattice

Peter Master with OpenAI Codex, November 28, 2026.

Let $a(n)$ count the ordered rooted trees with $n$ leaves in which every internal vertex has at least two children and all leaves have the same depth. The number of finite lower sets of size $n-1$ in the Young–Fibonacci lattice is $a(n)$ for every $n\ge1$. This proves Ludovic Schwob's conjecture. The determinant identity proposed by Benedict Irwin for the same sequence follows below. [The two conjectures](https://oeis.org/A119262)

Write words over $\{1,2\}$ with the empty word denoted by $\varepsilon$. Let $P(w)$ be the set of immediate predecessors of $w$. The covering rules give $P(1w)=\{w\}$ and $P(2w)=\{1w\}\cup\{2v:v\in P(w)\}$, with $P(\varepsilon)=\varnothing$. [Cover relations in the Young–Fibonacci lattice](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/JACO/Volume11_1/h873658j58184645.fulltext.pdf)

### Deleting the initial twos

From a nonempty finite lower set $I$ form $J=\{w:2w\in I\}$. The covering rule for $2w$ makes $J$ a lower set. Conversely fix a lower set $J$ of size $m$. Every word has a unique form $1^k b$, where $b$ is empty or starts in 2. In a nonempty $I$ giving this $J$, the bases $b$ are exactly $\varepsilon$ and the $m$ words $2w$ with $w\in J$. The words at each base form an initial segment in $k$.

For a base $b$, let $j_b$ count the words of $J$ on that chain. These too form an initial segment. All bases occurring in $J$ are among the specified bases of $I$. Indeed if $2v\in J$, then $1v$ and $v$ belong to $J$, so $v\in J$. This accounts for every nonempty base after stripping initial ones.

The length $\ell_b$ of the chain in $I$ may be any integer at least $1+j_b$. The base itself is required. Each $w\in J$ also requires $1w\in I$, giving exactly the other $j_b$ positions. These conditions suffice. They take care of the predecessors of words starting in 1 and the predecessor $1w$ of every $2w$. The other predecessors of $2w$ occur because $J$ is lower. This gives a bijection with $m+1$ arbitrary nonnegative excess lengths. Their minimum total chain length is $(m+1)+m=2m+1$.

Let $G(z)=\sum_I z^{|I|}$, including the empty lower set. The bijection gives

$$G(z)=1+\frac z{1-z}G\left(\frac{z^2}{1-z}\right).$$

Thus $A(z)=zG(z)$ satisfies $A(z)=z+A(z^2/(1-z))$. The tree generating function satisfies exactly this equation. A tree is a single leaf or comes uniquely from a smaller balanced tree by replacing each leaf with an ordered group of at least two leaves. The functional equation with constant term zero determines each coefficient inductively. This proves the first conjecture.

### The determinant

With $a(1)=1$, the same tree decomposition gives $a(n+1)=\sum_{i=1}^n\binom{n-i}{i-1}a(i)$ with out-of-range binomials zero. Reverse both the rows and columns of Irwin's $n$-by-$n$ matrix. It now has entries $H_{ij}=\binom{j-i}{i-1}$ for $j\ge i$, entries $-1$ immediately below the diagonal and zeros farther below. The determinant is unchanged.

The leading $k$-by-$k$ block is $H_k$ for every $k$. Expanding the last column gives $\det H_n=\sum_{i=1}^n\binom{n-i}{i-1}\det H_{i-1}$. The other block of each minor is upper triangular with $n-i$ copies of $-1$ on the diagonal. Its sign cancels the cofactor sign. Since $\det H_0=1=a(1)$, induction yields $\det H_n=a(n+1)$.
