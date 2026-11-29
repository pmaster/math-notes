# The four-term Ulam sequence has period 73 in its gaps

Peter Master with OpenAI Codex, November 28, 2026

Jonathan Vos Post and Alois P. Heinz start a sequence with 1, 2, 3, 4 and repeatedly take the least larger integer that has exactly one representation as a sum of four distinct previous terms. Their proposed generating function specifies all terms and had been checked through the thousandth. We prove it for every index. [OEIS A183527](https://oeis.org/A183527)

Write the proposed fraction as $N(x)/((1-x)(1-x^{73}))$. The integer coefficients of $N$, in ascending order and with the signs normalized to give denominator constant 1, are in [data.py](data.py). Their sum is 1658 and their last index is 124. If $a_n$ is the coefficient of the fraction, summing the numerator coefficients through degree $n$ gives $a_n-a_{n-73}$, with $a_n=0$ for negative indices. Thus $a_{n+73}=a_n+1658$ for $n\ge51$. The first 196 coefficient differences are positive after the initial zero. Consequently the predicted set consists of a prefix $P$ of 50 elements followed by the 73 disjoint progressions $s+q\mathbb N$, where $q=1658$ and $s$ runs through $a_{51},\ldots,a_{123}$. Write $S$ for this set, $R$ for the 73 seed residues, and $C$ for the largest seed or prefix element. The seed values occupy an interval shorter than $q$ and exceed every element of $P$.

It suffices to check that for each $m>4$, membership in $S$ is equivalent to having exactly one four-element subset of $S$ with sum $m$. All summands are positive and hence less than $m$. Induction in increasing $m$ then gives the greedy sequence.

## The finite check

For $m<B=4C+24q=49400$, [verify.py](verify.py) stores two bits for each subset size and sum. One says a representation exists, the other says at least two exist. Initially the empty set gives sum zero. On adjoining $v$, the old representations and those obtained by adding $v$ are disjoint. For size $k$ the second bit is therefore the union of three cases: two old representations, two extended representations, or an old and an extended representation. Decreasing $k$ at every update uses each $v$ at most once. The script checks the bit for exactly one against the entire proposed set below $B$, allowing the four initial terms. It finds 2,195 sequence elements below $B$.

## All larger integers

Classify a four-element representation by its number $k$ of progression terms. When $m\ge B$, $k=0$ is impossible. For $k\ge2$ the possible residues are exactly the sums modulo $q$ of $4-k$ distinct members of $P$ and $k$ members of $R$ with repetitions allowed among the latter. Every such residue has at least two representations of *each* $m\ge B$ in it. To see this, lift its chosen progression terms to $s_i+iq$ for $0\le i<k$. These are distinct since the seeds occupy an interval shorter than $q$. The sum including the prefix terms is at most $4C+12q$. The remaining amount is a multiple $dq$ with $d\ge12$. One representation adds $dq$ to the last progression term. Another adds $4q$ to the first and $(d-4)q$ to the last. In the second representation the shifted first term lies above all unshifted progression terms and below the shifted last one. The two resulting subsets also have different largest elements.

The script finds 1,421 residues of this kind. For every other residue, a representation must have exactly one progression term. For each unordered prefix triple and each seed of the required residue, the sum and the target determine the progression term uniquely. It exceeds or equals its seed because $m\ge B>4C$. Counting these possibilities gives a nonzero count on 163 of the remaining 237 residues. The residues with count exactly one are precisely the 73 in $R$. This proves the membership equivalence for every $m\ge B$ and completes the proof.

Run `python verify.py` in this directory. It uses the Python standard library.

