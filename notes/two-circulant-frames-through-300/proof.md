# Two-circulant complex equiangular tight frames through dimension 300

For each integer \(166\le d\le300\), there is a smooth real submanifold of \((\mathbb C^d)^2\) of dimension \(\lceil3d/2\rceil\) whose pairs generate two-circulant unit-norm \(d\times2d\) equiangular tight frames. Each dimension has a separate finite certificate. Together with Theorem 35 of Iverson, Jasper and Mixon, this proves their strong Conjecture 34 through \(d=300\), with its stated exception \(d=4\). Their medium Conjecture 20 holds through 300, including \(d=4\). The universal problems remain open. [Iverson, Jasper and Mixon, Sections 4 and 6](https://arxiv.org/html/2410.17379v1)

## Phases and correlations

Put \(h=\lfloor(d-1)/2\rfloor\), \(n=d-1\), and use indices modulo \(d\). Choose \(a_0=0\), \(a_{-j}=\overline{a_j}\), \(|a_j|=1\) for \(j\ne0\), and \(a_{d/2}=1\) for even \(d\). Also choose \(b_0=1\) and \(|b_j|=1\) for every \(j\). There are \(h+n\) independently variable phases. Define

\[
R_s=\sum_j a_j\overline{a_{j+s}}+b_j\overline{b_{j+s}}.
\]

Let \(F\in\mathbb R^n\) list the real and imaginary parts for \(1\le s<d/2\) and, when \(d\) is even, the real part for \(s=d/2\). From \(R_{-s}=\overline{R_s}\), \(F=0\) gives \(R_s=0\) for every nonzero \(s\). At \(s=0\) the sum is \(2d-1\).

Each rational anchor is \(z=(D^2-p^2+2ipD)/(D^2+p^2)\) for integers \(p,D\) with \(D>0\). The phase with real coordinate \(t\) has value \(zq(t)\), where \(q(t)=(1+it)/(1-it)\). Give the \(n\) certificate-selected phases these coordinates and freeze the other \(h\) phases for the contraction calculation. Write \(J=DF(0)\) in selected coordinates. Colbrook introduced the rational certificate format and contraction test used here. [Colbrook archive, certificate exposition](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/addad03d17dd3db10bec3c196ce2e4ebcade10f5/references/colbrook-frames-2026-09-11/conference-proof.md)

For every real \(t\), \(|q|=1,\ |q'|\le2,\ |q''|\le4\). For each product in \(R_s\), the sum of absolute Hessian entries is bounded by \(4+4+2\cdot2\cdot2=16\), also if both factors depend on one coordinate. Summing over \(2d\) products bounds the corresponding sum for each real equation by \(32d\). In the induced infinity norm,

\[
\|DF(t)-J\|_\infty\le32d\|t\|_\infty,\qquad
\|F(t)-F(0)-Jt\|_\infty\le16d\|t\|_\infty^2.
\]

The certificate supplies a rational matrix \(M\) and radius \(r\). The checkers establish \(a\ge\|MF(0)\|_\infty,\ b\ge\|I-MJ\|_\infty,\ K=\|M\|_\infty\) and compare

\[
b<1,\qquad a+br+16dKr^2<r,\qquad b+32dKr<1.
\]

Consequently \(t\mapsto t-MF(t)\) preserves the closed radius-\(r\) cube and contracts it. Its fixed point \(t_*\) satisfies \(F(t_*)=0\), since \(b<1\) makes \(MJ\), and hence \(M\), invertible. Moreover \(\|I-MDF(t_*)\|_\infty\le b+32dKr<1\). Thus the selected Jacobian is invertible at the exact solution. All inequalities here use the certificate’s rational inputs.

## A manifold of generating pairs

Now allow the remaining \(h\) independent phases to vary in local circle coordinates. The implicit function theorem solves the \(n\) selected coordinates smoothly in terms of these \(h\) free coordinates near the certified solution. This solution set is embedded in the space of phase sequences, since its free coordinates can be read back from the sequences. Restore one more circle parameter by multiplying every \(b_j\) by a common phase \(\lambda\). This preserves the correlations and \(\lambda\) is recovered as \(b_0\). This gives a smooth local \((h+1)\)-parameter family of distinct sequences.

Use circulants \(A_{ij}=a_{j-i}\) and \(B_{ij}=b_{j-i}\). They commute, \(A=A^*\), and \(B\) is normal. The correlations imply \(A^2+BB^*=(2d-1)I\). Therefore

\[
H=\begin{pmatrix}A&B\\ B^*&-A\end{pmatrix},
\qquad H^2=(2d-1)I,\qquad G=I+H/\sqrt{2d-1}
\]

satisfy \(G^2=2G\). The diagonal of \(G\) is one and all off-diagonal entries have modulus \(1/\sqrt{2d-1}\). The Gram matrix determines \(A,B\) and hence every phase.

Diagonalize the four circulant blocks using the same unitary Fourier matrix \(U\), then group the coordinates by frequency \(k\). Each resulting \(2\times2\) block \(G_k\) is Hermitian, has trace 2 from the diagonal blocks \(I\pm A/\sqrt{2d-1}\), and obeys \(G_k^2=2G_k\). Its eigenvalues are 0 and 2. At the certified point choose a positive diagonal entry indexed by \(p_k\) in each \(G_k\). Each entry stays positive on a common open neighborhood because there are finitely many \(k\). The row

\[
v_k=(G_k)_{p_k,:}/\sqrt{(G_k)_{p_kp_k}}
\]

is a smooth choice of factor with \(v_k^*v_k=G_k\), by the rank-one identity. Multiply \(v_k\) by an independent phase \(\mu_k\), obtaining the row \((x_k,y_k)\). With a consistent Fourier convention the circulants \(X=U^*\operatorname{diag}(x_k)U\), \(Y=U^*\operatorname{diag}(y_k)U\) satisfy \([X\ Y]^*[X\ Y]=G\). At each frequency \(|x_k|^2+|y_k|^2=\operatorname{tr}G_k=2\), giving \(XX^*+YY^*=2I\). Thus their first columns generate the desired frame by cyclic shifts.

These generating pairs have a smooth local inverse to the parameterization. The columns determine the two circulants, hence their Gram matrix and all \(A,B\) entries. Reading \(b_0\), normalizing \(b\) by \(b_0\), and reading the unselected phase coordinates recovers the first \(h+1\) parameters. At frequency \(k\), the phase of coordinate \(p_k\) in the recovered Fourier row is \(\mu_k\), since the chosen unphased pivot is strictly positive. These operations are smooth on local circle charts. In particular the parameterization is a smooth embedding after restricting to small open charts. Its real dimension is \(h+1+d=\lceil3d/2\rceil\). This counts generating pairs in the ambient synthesis space specified in Conjecture 34.

## Independent integer check

The archive includes a standard-library checker written for this calculation. Its arithmetic differs from Colbrook’s interval verifier. Round real and imaginary coordinates of every exact anchor independently to the nearest multiple of \(1/Q\), \(Q=2^{64}\), using integer division. The complex error per anchor is at most \(1/Q\). For two anchored factors of modulus at most one the error in \(z\overline w\) is at most \(2/Q+1/Q^2\le3/Q\). Each real component of the rounded correlation vector \(\widetilde F\) therefore differs from its exact counterpart by at most \(6d/Q\).

At zero, a rotating coordinate with sign \(\sigma\in\{1,-1\}\) contributes

\[
2i\sigma\bigl(z_j\overline{z_{j+s}}-z_{j-s}\overline{z_j}\bigr)
\]

to the derivative of its sequence’s correlation. An independent phase affects at most two sequence entries. Each derivative error after replacing the anchors by rounded values is thus at most \(24/Q\). Round each resulting real Jacobian component to the nearest multiple of \(1/S\), \(S=2^{20}\), to obtain \(C/S\) with \(C\) integral. The entrywise error in \(C/S\) relative to \(J\) is at most \(24/Q+1/(2S)\).

Write \(M=N/D_M\) as in the certificate. The checker uses exact Gaussian-integer correlations and rational comparisons with

\[
a=\|M\widetilde F\|_\infty+6dK/Q,\qquad
b=\frac{\|D_M S I-NC\|_\infty}{D_M S}
   +Kn\left(24/Q+1/(2S)\right).
\]

It computes \(NC\) via Python unbounded integers. Put \(m=\max |C_{kj}|\), \(L=m\max_i\sum_k|N_{ik}|\), and choose a power-of-256 base \(B>2L,2m\). Encode each row of \(C\) as \(\sum_j(C_{kj}+m)B^j\). Form the \(N_{ik}\)-weighted sum of these rows, then add \((L-m\sum_k N_{ik})\sum_j B^j\). The coefficient at digit \(j\) is \((NC)_{ij}+L\in[0,2L]\), so exact base-\(B\) decoding recovers every entry with no carries. The \(B\) in this paragraph denotes the packing base.

The certificate files are the proof inputs. Source data, floating-point root searches and residual displays are unnecessary to replay the exact test. Each certificate archive includes the exact inputs, reproduction commands and source attribution.
