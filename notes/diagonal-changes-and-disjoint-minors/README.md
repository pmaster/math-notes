# Diagonal changes and disjoint minors

Peter Master with OpenAI Codex.

Harald Helfgott asked whether a binary \(2n\)-by-\(2n\) matrix that retains rank at least \(2n-k\) after every change of diagonal has a complementary \(n\)-by-\(n\) submatrix of rank at least \(n-k\). The answer is yes, over every field. [Helfgott's question](https://mathoverflow.net/questions/339713)

Write \(N=2n\). Let \(r\) be the largest size of a nonsingular minor with disjoint row and column index sets. We prove that some diagonal \(D\) satisfies

$$
\operatorname{rank}(A+D)\le n+r.
$$

This implies \(r\ge n-k\) under Helfgott's hypothesis. The two index sets of an \(r\)-by-\(r\) witness can be enlarged to complementary sets of size \(n\) without losing that minor.

### The matching bound

Let \(e_i\) be the coordinate vectors and \(a_i\) the columns of \(A\). For a set \(J\) of indices, the vectors in the pairs \((e_i,a_i)\), \(i\in J\), are jointly independent precisely when the columns \(a_i\), \(i\in J\), stay independent after deleting the rows indexed by \(J\). Indeed, deleting those rows is passage to the quotient by the span of the \(e_i\) with \(i\in J\). The resulting rectangular matrix has full column rank exactly when some \(|J|\) of its rows give an invertible minor. Thus \(r\) is the maximum number of jointly independent pairs.

Apply Lovász's linear matroid parity theorem in its vector-pair form. It supplies a subspace \(K\) of dimension \(d\) and a partition of the indices into nonempty blocks \(C_j\) such that

$$
r=d+\sum_j\lfloor q_j/2\rfloor,
$$

where \(q_j\) is the dimension in \(F^N/K\) of the span of all images of \(e_i,a_i\) in block \(C_j\). The theorem is stated for arbitrary pairs of vectors, so a dependent pair is allowed. Lovász explicitly gives the arbitrary-field extension immediately after the theorem. In particular \(K\) and the coefficients used below are defined over the original field. [Lovász, *Singular spaces of matrices and their application in combinatorics*, Theorem 4, pp. 5–6 of the linked copy](https://lovasz.web.elte.hu/morepapers/singular.pdf)

### Choosing the diagonal

Write \(m_j=|C_j|\) and \(H=\sum_j\max(m_j-q_j,0)\). Among the blocks with \(m_j=q_j\) odd, let \(g\) count those for which the projected coordinate vectors are independent, and let \(b\) count the others.

For each of the \(g\) blocks, the projected coordinate vectors form a basis of the whole block span. Choose the diagonal entries \(d_i\) in that block so that

$$
\sum_{i\in C_j}(a_i+d_i e_i)=0\pmod K.
$$

This just expresses the negative of \(\sum a_i\) in that basis. The blocks have disjoint index sets, so all choices are compatible. Set the remaining diagonal entries to zero and put \(T=A+D\).

Two dimension counts suffice.

1. The quotient map \(x\mapsto Tx \bmod K\), restricted to the coordinate space of block \(C_j\), has kernel dimension at least \(m_j-q_j\) whenever \(m_j>q_j\). Each of the \(g\) other selected blocks contributes its nonzero vector with every block coordinate equal to one. These kernels in the domain have disjoint supports. Consequently some subspace of dimension at least \(H+g\) maps under \(T\) into \(K\). Rank-nullity gives \(\dim\ker T\ge H+g-d\).
2. Project the original coordinate vectors alone into \(F^N/K\). On each block with \(m_j>q_j\), at least \(m_j-q_j\) dimensions of its coordinate space belong to \(K\). On each of the \(b\) blocks, at least one dimension belongs to \(K\) because its projected coordinate vectors are dependent. Again the coordinate spaces have disjoint supports. Hence \(H+b\le d\), so \(\dim\ker T\ge 0\ge H+b-d\).

Adding these inequalities gives \(2\dim\ker T\ge 2H+g+b-2d\). For each block the integer \(m_j-q_j+(q_j\bmod 2)\) is at most \(2(m_j-q_j)\) when \(m_j>q_j\), is at most zero when \(m_j<q_j\), and counts exactly the odd blocks when \(m_j=q_j\). Therefore

$$
N-2r=\sum_j\bigl(m_j-q_j+(q_j\bmod2)\bigr)-2d
\le 2H+g+b-2d\le 2\dim\ker T .
$$

This gives \(\operatorname{rank}T\le n+r\) as claimed.

### Related work and checks

Fiedler and Markham proved a rank-preserving diagonal completion theorem under the stronger hypothesis that every disjoint minor of order \(r\) is nonsingular, where \(r\) is the off-diagonal rank. They assume \(N\ge 3r\) and exclude \((N,r)=(3,1)\). Helfgott's question allows singular disjoint minors of order \(r\). [Fiedler and Markham (1987)](https://doi.org/10.1016/0024-3795(87)90207-2) · [R. von Randow's review, with the hypotheses](https://zbmath.org/0607.15002)

For symmetric matrices over a prime-power residue ring, Lee proved a related bound. If the matrix retains rank at least \(s\ge6\) under every diagonal change, his lemma gives a disjoint square submatrix of rank at least \(s/4\). [Lee, *Quadratic polynomials of small modulus cannot represent OR*, Lemma 4.5](https://arxiv.org/pdf/1509.08896#page=9)

The accompanying Python program checks the binary inequality directly by changing every diagonal and testing every balanced row set on each input matrix. The Lean file verifies the final integer inequalities, taking the two dimension estimates and the matroid matching formula as hypotheses. The linear algebra behind those hypotheses is proved above.
