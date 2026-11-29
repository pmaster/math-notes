# The one-and-three degree graph asymptotic

Peter Master with OpenAI Codex, November 28, 2026.

Let $a_n$ count labeled simple graphs on $2n$ vertices with the degree sequence of an unrooted binary tree. There are $n-1$ vertices of degree three and $n+1$ of degree one. The graphs counted may be disconnected. We obtain Vaclav Kotesovec's proposed equivalent

$$
a_n\sim\frac{2^{5n-1/2}n^{2n-3/2}}
 {\sqrt\pi\,3^{n-1}\exp(2n+21/16)} .
$$

The separate recurrence conjectured by Kauers and Koutschan was proved in 2026 by Chyzak, Huang and Kauers. The asymptotic here is a specialization of an earlier theorem on random graphs with a prescribed degree sequence. [A339987](https://oeis.org/A339987) · [Chyzak, Huang and Kauers](https://arxiv.org/abs/2607.20299) · [Janson, Corollary 1.5](https://arxiv.org/abs/math/0609802)

Choose the $n-1$ trivalent labels in $\binom{2n}{n-1}$ ways. For this fixed assignment attach $d_i$ distinct half-edges to vertex $i$ and pair the $4n-2$ half-edges uniformly. There are $(4n-3)!!$ pairings. Each simple graph occurs in exactly $\prod_i d_i!=6^{n-1}$ of them, since one may independently assign its incident edges to the half-edges at every vertex. It follows that

$$
a_n=\binom{2n}{n-1}\frac{(4n-3)!!}{6^{n-1}}\Pr(\mathrm{simple}).
$$

For bounded degrees and a number of edges tending to infinity, Janson's corollary gives $\Pr(\mathrm{simple})=\exp(-\Lambda_n-\Lambda_n^2)+o(1)$, where

$$
\Lambda_n=\frac{\sum_i d_i(d_i-1)}{2\sum_i d_i}
=\frac{3(n-1)}{4n-2}\longrightarrow\frac34 .
$$

Thus the simplicity probability tends to $\exp(-21/16)$. Stirling's formula gives

$$
\binom{2n}{n-1}\sim\frac{4^n}{\sqrt{\pi n}},\qquad
(4n-3)!!=\frac{(4n)!}{(4n-1)2^{2n}(2n)!}
\sim\frac{\sqrt{2}}{4n}\left(\frac{4n}{e}\right)^{2n}.
$$

Substitution yields the displayed equivalent, including the constant.
