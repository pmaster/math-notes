# A pair cover whose subdivided chords give no longer endpoint path

Peter Master with OpenAI Codex, November 2026

MathOverflow 152204 asks whether every cover of a path's vertices by two-element sets gives a longer path between the same endpoints when each pair is joined through a new vertex. The answer is **no**. Our example has 75 original vertices and 64 new vertices. The maximum length between its two endpoints is 74 edges. [Original question](https://mathoverflow.net/questions/152204)

## Construction

Number the original vertices from 0 through 74 and join consecutive vertices. Partition this line into nine successive blocks using the parameters

$$
(k_0,\ldots,k_8)=(0,13,5,8,7,11,4,11,0).
$$

A block with positive parameter $k$ has $k+2$ vertices in the order $a_0,\ldots,a_{k-1},M,R$. Put each pair $\{a_i,R\}$ in the cover and write $L=a_0$. A block with parameter zero consists of its anchor alone, so $L=M=R$. In addition to the within-block pairs, put in five pairs joining the anchors of the following pairs of blocks, in this order:

$$
(0,5),\quad (2,6),\quad (3,8),\quad (1,4),\quad (1,7).
$$

Each anchor occurs in the list. Every other original vertex belongs to a within-block pair. There are 59 within-block pairs and five between-block pairs. Give each its own new vertex adjacent to exactly the two members of the pair, as in the question.

The starting point is the nine-anchor pattern proposed by Matt F. (now displayed as user44143) and the fan blocks introduced by fedja for a related question allowing outside vertices with three or more neighbors. Their construction includes an outside vertex adjacent to anchors 1, 4 and 7. Here the pairs $(1,4)$ and $(1,7)$ have two separate outside vertices. A path can use both. The calculation below includes that possibility. Zach Hunter also investigated pair covers and reported a weighted example together with the obstruction to using that example directly. [Matt F.'s pattern](https://mathoverflow.net/a/384938) · [fedja's construction](https://mathoverflow.net/a/385376) · [Hunter's weighted example](https://mathoverflow.net/a/385161)

## Proof of the maximum

Call the five paths between anchors *long chords* and the eight original edges between successive blocks *joins*. Consider a simple path from 0 to 74 and mark the long chords it uses. At any cut between successive blocks, the path crosses an odd number of times because its endpoints lie on opposite sides. The chords crossing the cut have already been marked, so the join at that cut is used precisely when an even number of marked chords cross. This determines all used joins from five bits.

Attach one extra half-edge at the global start and one at the global end to mark the endpoints. The used external half-edges at a block then number zero, two or four. A block with zero is absent. Two are joined inside the block. Four are possible only at block 1, where both long chords meet the same anchor. Simplicity forces those two half-edges to join immediately at $M$. The other two must join $L$ to $R$ without touching $M$. These pairings and the external edges give either a single start-to-end route or a route and one or more separate cycles. A choice of chords yielding separate cycles cannot occur in a single path.

For a positive block, count the original and new vertices used inside it. Its maximum contributions for the possible segments are

| Local endpoints | Maximum vertices |
|---|---:|
| $L,R$ | $k+2$ |
| $L,M$ | $k+4$ |
| $M,R$ | $k+3$ |
| $M,M$ | $1$ |
| $L,R$ while avoiding $M$ | $k+2$ |

Every $k$ used here is at least two. A path ending at $R$ can use a fan chord only on its last move. From $L$ it can follow the spine through $M$ or visit every leaf and use the last leaf's chord. From $M$ it can visit every leaf in reverse order and use the first leaf's chord. For $L$ to $M$, at most two extra vertices can occur because all fan chords pass through $R$. The path taking the chord from $a_0$ to $R$, the chord from $R$ to $a_1$, then the spine to $M$ attains the bound. A single-vertex block contributes one when visited. The two segments at a block with four half-edges attain their bounds simultaneously.

For each connected choice, sum these contributions, add one new vertex per marked long chord and subtract one to convert vertices to edges. Here are the resulting lengths. If the chord numbered $j$ in the displayed list is used, its bit contributes $2^j$ to the mask, beginning at $j=0$. Each row gives its eight masks in increasing order.

| Masks | Maximum lengths |
|---|---|
| 0 to 7 | 74, 35, 46, 65, 36, 38, 68, 46 |
| 8 to 15 | 61, disconnected, 69, 74, 42, 64, 72, 74 |
| 16 to 23 | 33, 74, disconnected, 65, 74, 74, 63, disconnected |
| 24 to 31 | 61, 44, 74, 71, disconnected, 63, 74, 74 |

For example, mask 1 uses only the chord from block 0 to block 5. It skips blocks 1 through 4. The contributions from blocks 0, 5, 6, 7 and 8 are 1, 14, 6, 13 and 1, totaling 35. Adding the chord vertex and subtracting one gives 35 edges. Over all masks the maximum is 74, attained by the original path.

## Reproduction

Run these commands in this directory with Python 3.10 or later. Both scripts use the standard library.

```text
python ports.py
python frontier.py
```

The first script enumerates the 32 masks and checks the local table values by searching the individual blocks. The second builds the pair cover and checks the whole graph using a different algorithm. It represents a subdivided chord by a single edge of weight two. It processes edges in order of their smaller endpoint and retains, on vertices meeting future edges, the used degrees and the connected components of the selected forest. It rejects a cycle, an invalid final degree, or a component closed before the target. Thus its surviving complete configurations are exactly the simple endpoint paths. For each state it retains the largest weight. The peak is 176 states, and the final weight is 74.
