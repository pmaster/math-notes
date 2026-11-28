# A 680-dimensional code for the seven-cycle

Peter Master with OpenAI Codex, November 28, 2026.

An explicit independent set in the 680th strong power of the seven-cycle gives
$$
\Theta(C_7)>3.25883902501314513.
$$
The exact number of words is the integer $M$ in the [certificate](certificate.json). Its 680th root lies strictly between 3.25883902501314513 and 3.25883902501314514. Leo Tang's certificate at the same dimension gives 3.25883870544460883 to 17 decimal places. The comparison reduces to one integer inequality. The exact Shannon capacity remains open. [Tang's certificate](https://github.com/gomyway/c9-shannon-c7-lower-bound-certificate/tree/b5d6c2c2c981f89f5c62f3db9d26dab045464f81) · [Optimization constants table](https://teorth.github.io/optimizationproblems/constants/9a.html)

## Construction and verification

The November 26 manuscript *Coordinated Edits of Rectangle Codes* reports a 700-dimensional rate strictly between $3.258840600867091819$ and $3.258840600867091820$, improving İnan’s November 25 construction at that dimension. [November 26 manuscript and certificate](https://github.com/k4its1t/c7-shannon-capacity-certificates/tree/3f675ffc63f3d9f6189dbca61c8e7cc9d8c0002a/coordinated-edits)

André Röhrig reported $3.25883916095583330$ in the same 680 dimensions on November 24, 2026. His certificate contains more words than ours, and his verifier uses the same two-bit neutral/active calculation described below. On November 25 Emirhan İnan reported $3.2588405876641976$ in 700 dimensions. Both updates to the optimization constants table were open on November 28. Our code gives an independent improvement over Tang’s specific 680-dimensional construction. [Röhrig’s construction and method](https://github.com/AndreRoehrig/optimization-constants-certificates/blob/812a0aa62e5ca32d6c3d09efa98045dca0bc6489/notes/c9.md) · [November 24 report](https://github.com/teorth/optimizationproblems/pull/392) · [İnan’s certificate](https://doi.org/10.5281/zenodo.24517880) · [November 25 report](https://github.com/teorth/optimizationproblems/pull/398)

An independent code in dimension $d$ consists of words in $(\mathbb Z/7\mathbb Z)^d$ such that each distinct pair differs by a residue outside $\{0,1,-1\}$ in at least one coordinate. A code of size $M$ gives the lower bound $M^{1/d}$ for the Shannon capacity.

We use the original 367-word base data, Gao's product, the heterogeneous products of Tandon, the seven families and terminal code of Buys, Polak and Zuiddam, and Tang's nested left patterns. The new certificate changes two nested products and the orientation of one output. In Tang's notation its first input uses `N<N<S<G15X,G5,P15X>,G5>,G5>` and its third input uses `N<N<S<G15AX,sG10A,P15A8>,sG10A>,sG10A>`. The middle input is the same as Tang's. The three inputs have dimensions 35, 75 and 60. Applying rule `S3b` gives a tuple in dimension 170. Terminal code `K4a` takes four copies and gives the stated size in dimension 680. The side counts, seven-family admissibility and terminal separation can all be checked from the base data with integer arithmetic. [Polak and Schrijver](https://arxiv.org/abs/1808.07438) · [Gao](https://arxiv.org/abs/2607.27869) · [Buys, Polak and Zuiddam](https://arxiv.org/abs/2607.29681) · [Tandon](https://arxiv.org/abs/2608.30273) · [Tang](https://github.com/gomyway/c9-shannon-c7-lower-bound-certificate/tree/b5d6c2c2c981f89f5c62f3db9d26dab045464f81)

With Python 3.9 or later, clone the pinned reference checker and run the following commands from this directory. The [verification script](verify.py) checks the reference files, runs Tang's unmodified checker on the new expression, compares both exact word counts and verifies the decimal interval.

```sh
git clone https://github.com/gomyway/c9-shannon-c7-lower-bound-certificate tang
git -C tang checkout b5d6c2c2c981f89f5c62f3db9d26dab045464f81
python verify.py tang
```

[Arithmetic.lean](Arithmetic.lean) separately checks the integer inequality and both decimal endpoints in the Lean kernel. It requires only Lean's standard library and was checked in Lean 4.33.1. Its three theorems use no axioms. The combinatorial construction is checked by the Python verifier using the cited product theorems.

## How the search counts neighborhoods

At a leaf, write $X^0$ for the neutral auxiliary set and $X^r=X^H\cup X^V$ for its active part. For each point $w$ in a transformed family, record a subset $m(w)$ of $\{0,1\}$. It contains 0 if the closed neighborhood of $w$ meets $X^0$ and 1 if the neighborhood meets $X^r$.

In a Gao product, the new neutral reference consists of the neutral-neutral and active-active Cartesian products. The active reference consists of the neutral-active and active-neutral products. Closed neighborhoods also multiply. Hence $m((u,v))=\{(a+b)\bmod 2\mid a\in m(u),\ b\in m(v)\}$. Each of the seven source families is a disjoint union of Cartesian-product blocks. Add counts over the blocks and use the parity rule within each block.

For each family let $T$ count all masks, $A$ the nonempty masks and $S$ the singleton masks. Let $D$ be the number of $\{0\}$ masks minus the number of $\{1\}$ masks. Each statistic multiplies for Cartesian products. For $D$ this follows by multiplying the two singleton signs. Exactly $T-A+(S-D)/2$ points lie outside the closed neighborhood of the neutral reference. Applying this rule to all seven families requires 28 integers per node at every depth. We searched 75,789 left patterns this way. Tang’s block checker verifies the selected construction independently.
[Parity.lean](Parity.lean) verifies the neighborhood rule for product families, multiplication of the four statistics, and the formula for the count outside the neutral reference. These results also use no axioms.
