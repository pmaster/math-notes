# Color changes in a staircase

Let $0\le c\le r<m$ index the cells of the lower triangular part of an $m$ by $m$ grid. Two cells are neighbors if they share a side. Hardin requires every cell to have at most one neighbor of a different color. He allows three colors and names them in order of first appearance. For $m=n+2$, the following count proves the generating function and the two parity formulas conjectured by Colin Barker. [OEIS A194772](https://oeis.org/A194772)

Mark an edge when its ends have different colors. The marked edges form a matching. On any unit square one marked edge forces the opposite edge to be marked: the two edges incident with the first one are unmarked, so the colors on the opposite edge are those of the original edge. Hence a mark between columns $h-1,h$ propagates in every row $h,\ldots,m-1$. Call this a column cut at $h$. A mark between rows $v-1,v$ likewise propagates through columns $0,\ldots,v-1$ and gives a row cut at $v$. Each cut index lies between $1$ and $m-1$.

Two column cuts cannot be consecutive, since their edges in the bottom row would share a cell. Two row cuts cannot be consecutive, by the same argument in the first column. A row cut $v$ and column cut $h$ must satisfy $v<h$. Otherwise their marked edges at row $v$ and column $h-1$ meet. Conversely, these three restrictions make the edges belonging to the cuts a matching, since the column cuts start strictly below all the row cuts.

The cuts divide the triangle into connected pieces. Above the final row cut each horizontal band is connected, as each of its rows meets the first column. To the right of the first column cut each vertical band is connected, as each column meets the bottom row. The middle piece has both properties: its rows meet the first column, and that column runs throughout the piece. With either kind of cut absent the same description simply omits the corresponding bands. Consecutive pieces, in order from top to bottom and then left to right, share a cut, and no other two pieces share an edge. The quotient is thus a path on $k+1$ vertices if there are $k$ cuts.

For $k=0$ there is one normalized coloring. For $k>0$, the path has $3\cdot 2^k$ labelled proper colorings. Each uses at least two colors, so its orbit under permutations of all three colors has size six. Numbering colors in order of their first appearance selects one representative of every orbit. Thus there are $2^{k-1}$ normalized colorings for each nonempty cut pattern.

Put $L=m-1$. In the word of length $L$ specifying the cuts, all row cuts precede all column cuts, and marks of the same kind need at least one blank between them. For $r\ge1$ marks of one kind the marks and mandatory internal blanks use $2r-1$ positions. Each mark also creates one further place for extra blanks, in addition to the initial place common to the whole word. Giving every mark weight two, the contribution of a nonempty block of one kind is therefore

$$\sum_{r\ge1}\frac{2^r x^{2r-1}}{(1-x)^r}=\frac{2x}{1-x-2x^2}.$$

The row and column blocks can independently be empty. An extra initial run of blanks contributes $1/(1-x)$. Halving a nonempty pattern's weight and giving the empty pattern weight one gives the normalized series

$$W(x)=\frac{1}{2(1-x)}\left[1+\left(1+\frac{2x}{1-x-2x^2}\right)^2\right].$$

Here $[x^L]W$ counts triangles of side $L+1$. Its first two coefficients are $1,3$. The source series starting at $n=1$ is $(W-1-3x)/x$, which simplifies to

$$\frac{x(7-4x-17x^2+4x^3+12x^4)}{(1-x)(1+x)^2(1-2x)^2}.$$

The denominator gives $a(n)=3a(n-1)+a(n-2)-7a(n-3)+4a(n-5)$ from $n=6$. Barker's two formulas combine as $54a(n)=2^{n+4}(3n+8)+27+(7-6n)(-1)^n$. This expression is a sum of a constant, a linear polynomial times $(-1)^n$, and a linear polynomial times $2^n$. It has the same recurrence and agrees at $n=1,\ldots,5$, proving both parity formulas for every positive index. [Exact algebra and direct coloring checks](check.py)
