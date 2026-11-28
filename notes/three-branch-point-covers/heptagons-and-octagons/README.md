# Connected covers with cusp widths 7 and 8

Peter Master with OpenAI Codex, November 28, 2026.

Let $p,q,f,g$ be positive integers and let $d=7p+8q$. There is a transitive triple $a,b,c\in S_d$ with $abc=1$ and cycle partitions

$$
(2^{(d-f)/2},1^f),\qquad (3^{(d-g)/3},1^g),\qquad (7^p,8^q)
$$

if and only if

$$
p+2q+12=3f+4g+12h \tag{1}
$$

for an integer $h\geq0$. The proof constructs permutations for every such choice. The associated connected three-branch-point cover has genus $h$.

For branch orders two and three, the third partitions supported on $\{7,8\}$ with gcd one have $p,q>0$. The first two gcd conditions require $f,g>0$. Equation (1) implies $d\equiv f\bmod 2$ and $d\equiv g\bmod 3$. It also implies $f,g<d$, since $p+2q+12<3d$ for $p,q\ge1$. All three partitions are nontrivial, and their orders $2,3,56$ give $1/2+1/3+1/56<1$. Thus (1) describes exactly the admissible triples in this class. For necessity, the cycle counts give Euler characteristic $(d+f)/2+(d+2g)/3+(p+q)-d=2-2h$, which rearranges to (1). The monodromy criterion and the original conjecture are stated in [Liu, Sun, Xu, Ye and Zhou, §2](https://arxiv.org/abs/2609.23663).

## A join that preserves the face lengths

Use right-to-left composition. A diagram consists of $a,b$ on a finite set of darts, with $a$ an involution, and a marked dart $u$ such that $v=a(u)\ne u$ and $F^3(u)=v$, where $F=ab$. A face is a cycle of $F$. In the diagrams below all faces have lengths seven or eight. A diagram is connected if the undirected graph of its $a$- and $b$-edges is connected. Call its marked edge removable when deleting the $a$-edge $\{u,v\}$ leaves a connected graph, retaining every $b$-edge. A seed needs to be connected. A module must also have a removable marked edge.

Take disjoint connected diagrams, with marks $u,s$ and partners $v=a(u),t=a(s)$. In their disjoint union, replace $(u\,v),(s\,t)$ by $(u\,t),(s\,v)$ and leave $b$ unchanged. The new face permutation is $F'=(u\,s)(v\,t)F$. The two old marked faces and their replacements are

$$
(u\,X\,v\,Y),\ (s\,W\,t\,Z)
\quad\longmapsto\quad
(u\,X\,t\,Z),\ (s\,W\,v\,Y).
$$

Here $X,W$ each contain two darts. The new first face has the old second length and the new second face has the old first length. All other faces retain their cycles. Each factor therefore has the multiset union of its two input cycle partitions, with the third factor taken to be $(F')^{-1}$. Also $(F')^3(u)=t$, so $u$ is a mark for the joined diagram.

If the second input is a module, deleting its marked edge leaves it connected. In the first input the deletion gives at most two components, each containing $u$ or $v$. The new cross edges from $u$ to $t$ and $v$ to $s$ connect all components. This proves transitivity and allows further joins at $u$. Related joins of coset diagrams appear in [Stothers, §3](https://doi.org/10.1017/S0017089512000298) and [Jones, *Joining dessins together*](https://arxiv.org/abs/1810.03960).

## Seven modules and 31 starting diagrams

The finite certificate supplies a module for each of the following increments. Each row lists its actual counts of 7-cycles, 8-cycles, $a$-fixed darts and $b$-fixed darts. The last column is the change in genus when joining the module to a seed, computed from (1).

| $p$ | $q$ | $f$ | $g$ | $\Delta h$ |
|---:|---:|---:|---:|---:|
|12|0|0|0|1|
|0|6|0|0|1|
|4|4|0|0|1|
|6|0|2|0|0|
|4|0|0|1|0|
|0|3|2|0|0|
|0|4|0|2|0|

Starting with an admissible tuple, subtract any row for which the four remaining counts are positive and the remaining genus is nonnegative. Equation (1) is preserved and $p+q$ decreases.

Suppose no subtraction is possible. If $p\ge13$ and $h\ge1$, the first row is available. If $p\ge13$ and $h=0$, use the fourth row when $f\ge3$ or the fifth when $g\ge2$. The only remaining case has $3f+4g\le10$, contrary to (1). If $q\ge7$ and $h\ge1$, the second row is available. If $q\ge7$ and $h=0$, use the sixth row when $f\ge3$ or the seventh when $g\ge3$. Otherwise $3f+4g\le14$, again contradicting (1). Consequently every terminal tuple lies in

$$
1\le p\le12,\quad 1\le q\le6,\quad 1\le f\le12,\quad 1\le g\le9.
$$

The last two bounds use $3f+4g\le p+2q+12\le36$. Checking (1) and the seven subtractions on this box leaves exactly 31 terminal tuples. For each, the certificate gives a connected diagram with the stated mark. Reversing the sequence of reductions with the joins constructs the required transitive permutations. This proves sufficiency in every degree.

## Checking the finite certificate

The 38 entries of [fixtures.json](fixtures.json) each specify the four counts, the mark and the image list of $a$ on the darts $0,\ldots,d-1$. The $b$-cycles are $(0\,1\,2),(3\,4\,5),\ldots$ on the first $d-g$ darts, followed by $g$ fixed points. These data suffice to check the finite claims directly. The verifier computes $c=(ab)^{-1}$ and follows its cycles. It also checks the product on each dart, transitivity, the equation defining the mark and, for each module, connectivity after deleting its marked edge.

Run the checker with Python 3.10 or later.

~~~sh
python hept_oct.py
~~~

It verifies the 31 seeds and seven modules, tests their 217 pairwise joins, and reconstructs all 2,136 admissible tuples with $1\le p\le22$ and $1\le q\le15$. To obtain one witness, give the four integers $p,q,f,g$. For example, the following emits a degree-115 genus-two triple with 13 heptagons, three octagons and one fixed point in each of the first two permutations.

~~~sh
python hept_oct.py 13 3 1 1
~~~

The command checks the requested tuple before producing image lists. The unbounded conclusion follows from the reduction and the join.

## Relation to earlier results

These covers correspond to finite-index subgroups of the modular group. Here $f$ and $g$ count elliptic points, and the cusp split records the widths with their multiplicities. Millington proved existence when the number of cusps and the short signature are prescribed. Specifying every cusp width is a further condition. Tiwari and Reddy discuss that distinction and the earlier work of Stothers on cusp splitting. [Kulkarni's proof](https://archive.mpim-bonn.mpg.de/2144/1/preprint_1984_49.pdf) · [Stothers](https://doi.org/10.1017/S0305004100048362) · [Tiwari and Reddy, §5](https://doi.org/10.1090/conm/811/16250)

The earlier finite verification through degree 31 and the classification of two-part branch partitions cover some tuples here. Song, Wen and Zhang have also announced a proof for every compatible datum of prime degree. A search in the cited literature and public repositories did not identify a theorem covering this entire width pair in composite degree. [Degree-31 enumeration](https://arxiv.org/abs/2512.06545) · [Two-part classification](https://arxiv.org/abs/2305.06634) · [Prime-degree preprint](https://arxiv.org/abs/2609.20572)

For instance, $p=1+12k,\ q=3,\ f=g=1$ has $4+12k$ faces and genus $1+k$. At $k=1+5j$ these degrees are $115+420j$, all composite. The earlier leaf-budget construction cannot supply this example from its sufficient condition, since every nondistinguished face costs at least five and $f+g=2$. More generally the theorem imposes no bound on genus or on admissible fixed-point counts.
