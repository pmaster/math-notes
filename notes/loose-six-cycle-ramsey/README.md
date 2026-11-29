# The diagonal Ramsey number of the 4-uniform loose six-cycle

**Theorem.** $R(C^4_6,C^4_6)=20$.

A loose six-cycle has six 4-edges in cyclic order. Consecutive edges meet in one vertex, nonconsecutive edges are disjoint, and there are 18 distinct vertices. Omidi and Shahsiah proved that the diagonal number for the loose five-cycle is 17 and that the six-cycle number is either 20 or 21. We prove the upper bound 20 using a finite certificate. [Omidi and Shahsiah, Corollary 3.4](https://arxiv.org/pdf/1603.01697)

The 2026 survey gives the four-uniform diagonal formula without a parity restriction and cites the 2017 paper of Omidi and Shahsiah. In the authors’ Corollary 3.4 the equality is for odd lengths. Their later account also describes the even diagonal as outside the proved cases. For six edges the lower and upper bounds in that corollary are 20 and 21. [Small Ramsey Numbers, §7.2.1(e)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/DS1/pdf) · [Shahsiah, introduction and reference 7](https://arxiv.org/pdf/1806.07720)

## Lower bound

On 19 vertices, color every 4-edge contained in a fixed set of 17 vertices red, and color all other 4-edges blue. A red loose six-cycle needs 18 vertices. Each blue edge contains at least one of the two vertices outside the red clique. Each of those vertices belongs to at most two cycle edges, so they cannot cover six edges.

## Upper bound

Consider an arbitrary red-blue coloring on 20 vertices. By the known five-cycle Ramsey number, it contains a monochromatic loose five-cycle. Exchange the color names if necessary. Label its red edges $E_i=\{3i,3i+1,3i+2,3i+3\}$, reading labels modulo 15, for $0\le i<5$. The other five vertices are $15,16,17,18,19$. Call the two vertices of $E_i$ shared with neighboring cycle edges its endpoints.

**Some red edge is obtained by replacing an endpoint of one $E_i$ with an outside vertex.** Rotating or reflecting the five-cycle and relabeling the outside vertices permits us to take the new edge to be $\{1,2,3,15\}$. These six red edges are the six unit clauses of the certificate. The verified unsatisfiability below implies that any coloring containing these six red edges has a monochromatic loose six-cycle.

**All such endpoint replacements are blue.** First suppose that some blue edge contains an endpoint and a private vertex of the same $E_i$, together with two outside vertices. Dihedral symmetry, permutation of the two private vertices in one edge, and permutation of the outsiders permit us to take it to be $\{0,1,15,16\}$. The following six blue edges are in cycle order.

$$
\{0,1,15,16\},\
\{1,2,3,17\},\
\{4,5,6,17\},\
\{6,7,8,18\},\
\{10,11,12,18\},\
\{12,13,14,15\}.
$$

The last five are endpoint replacements of the five original red edges. If every edge of the stated two-outside-vertex form is red, replace $E_0$ with the two red edges $\{0,1,15,16\}$ and $\{2,3,16,17\}$. They, followed by $E_1,E_2,E_3,E_4$, form a red loose six-cycle. This is the endpoint-replacement case split from the 2016 paper's Lemma 3.1, specialized to five outside vertices. The explicit cycles above use only four of them.

## Finite certificate for the red replacement

The certificate uses 417 distinct 4-edges of the complete hypergraph on the 20 labeled vertices. Variable $i$ is true when 4-edge $i$ is red. File `geometry.json` gives each edge as a bit mask, with bit $v$ representing vertex $v$. Variable numbering starts at one.

The CNF has 1,554 clauses. Its six units are precisely the prescribed red edges. Each of the remaining 1,548 clauses contains six variables of the same sign. Their six 4-edges form a genuine loose six-cycle. A positive clause excludes an all-blue cycle and a negative clause excludes an all-red cycle. Consequently, any coloring avoiding monochromatic six-cycles and having the six prescribed red edges would satisfy the CNF. This implication also holds for colorings with no symmetry or invariance.

The proof trace derives the empty clause by reverse unit propagation. The standard-library verifier checks every edge and cycle, the six units, and all 4,686 proof additions. For each addition it negates the proposed clause and checks for a contradiction under unit propagation from earlier clauses. It retains previously justified clauses when the trace deletes them. This preserves the validity of later unit-propagation inferences. No SAT solver is needed to replay the certificate.

From this directory, run `python verify.py` with Python 3.10 or later, without `-O`. Expected outputs include 384 negative cycle clauses, 1,164 positive cycle clauses, 4,686 verified additions and `empty_clause: true`.

The coloring on 19 vertices and the upper bound cover both sides of the claimed Ramsey number. The result settles this finite instance of the broader uniform-cycle conjecture.

The archive contains the Python verifier, the two-coloring constraints, the proof trace, and the complete Lean sources. Unzip it and run `python verify.py` to replay the certificate. [Download the reproducible proof](proof-and-certificate.zip)
