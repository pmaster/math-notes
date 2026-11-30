# A nine-vertex planar multigraph

The graph has strong chromatic index exactly `floor(9D/2)−5` for every integer D ≥ 5. Run the drawing and conflict checks from this directory.

```text
python verify_witness.py
```

The checker uses only integer coordinates and exact orientation arithmetic.
It has no `networkx` dependency.  The coordinates were obtained from a
planar-layout search and then frozen as integers; the checker independently
checks every disjoint edge pair for crossings and rejects any third vertex
lying in a support segment, including collinear overlap cases.

| vertex | integer coordinate |
|---:|---:|
| 0 | (−9688, −4062) |
| 1 | (−1250, 2969) |
| 2 | (156, −2656) |
| 3 | (5781, −1250) |
| 4 | (10000, −4062) |
| 5 | (156, 5781) |
| 6 | (−1250, 4375) |
| 7 | (−1250, −1250) |
| 8 | (−2656, 156) |

| edge type | demand |
|---|---:|
| 02, 04, 06, 08, 12, 13, 16 | 1 |
| 07, 18 | D − 4 |
| 56 | D − 2 |
| 17, 35, 45 | 1 |
| 23, 24, 34 | balanced total `floor(3(D−2)/2)` |

For the triangle split let `k = floor((D−2)/2)`. The degree parameter is `2k+2` or `2k+3`.

| parity | (d23, d24, d34) | degrees at (2,3,4) |
|---|---|---|
| even | (k, k, k) | (D, D, D) |
| odd | (k+1, k, k) | (D, D, D−1) |

The 14 Q edge types are every support edge except 35 and 45.  All
`C(14,2) = 91` Q pairs conflict.  The two recycled colors are distinct:

| edge absorbed | Q color type | reason |
|---|---|---|
| 35 | Q(07) | no shared endpoint and no host edge joins their endpoints |
| 45 | Q(17) | no shared endpoint and no host edge joins their endpoints |

Both recycled Q types are positive for every `D ≥ 5` (`d07=D−4≥1` and `d17=1`),
and the verifier checks the exact degree totals for both parity cases.

Give each copy of each of the fourteen distinguished types its own color. The copy of 35 can reuse a color of 07, and the copy of 45 the color of 17. Conversely, every pair of distinguished copies conflicts, so the coloring is optimal. Their total is

    8 + 2(D−4) + (D−2) + floor(3(D−2)/2) = floor(9D/2)−5.

The example uses nine vertices at every degree. For comparison, the description of the even-degree octahedral example in the 2019 paper assigns multiplicity D/2−1 to three triangle edges, leaves nine other octahedral edges, and adds 3(D−4) leaves. Its edge count by that description is 9D/2−6. The paper states 9D/2−3. This arithmetic concerns that specific construction. [Kang and van Loon, page 6](https://emis.de/ft/29413).
