# Ordered trees counted by a constrained planar walk

Peter Master with OpenAI Codex, November 28, 2026.

Gus Wiseman asked in 2022 whether the walks of A284778 count the ordered rooted trees with $n+3$ vertices, no vertex of undirected degree two, and more than one branch at the root. We derive the generating function from both object classes. [Original conjecture and examples](https://oeis.org/A284778)

### Walks

The walk starts at $(0,0)$ and ends at $(n,0)$ in $n+1$ steps. Each step has horizontal displacement at most one. The total deficit from $n+1$ unit horizontal displacements is exactly one. Thus a walk uses a single north step $N=(0,1)$ and no $(-1,1)$ steps. Its other steps are northeast $U$, east $E$, or southeast $D$. Such walks are self-avoiding because the horizontal coordinate strictly increases except at the single north step.

Before $N$ the walk is on or below the diagonal. A north step is allowed only on or above it, so the preceding steps must all be $U$. Immediately after $N$ the walk lies one unit above the diagonal. It may take further $U$ steps there, but it must use a $D$ before it can take an $E$ or finish. This $D$ brings it one unit below the diagonal. Every walk therefore has a unique initial segment $U^k N U^j D$, with $k,j\ge0$. After it the height is $h=k+j$ and all $U,E,D$ steps are allowed subject only to nonnegative height and a final return to zero.

Let $M(x)$ count ordinary Motzkin excursions by length. Splitting at the first step and first return gives $M=1+xM+x^2M^2$. An excursion from height $h$ down to zero has generating function $x^hM^{h+1}$: separate it at its first down-step to each successive lower level. The initial segment consumes $h+1$ units of horizontal displacement and admits $h+1$ choices of $k$. Consequently the walk generating function, by horizontal displacement, is

$$
W(x)=\sum_{h\ge0}(h+1)x^{2h+1}M^{h+1}
     =\frac{xM}{(1-x^2 M)^2}.
$$

### Trees

For a subtree attached to its parent, the prohibition on undirected degree two forbids exactly one child. If $T(x)$ counts these subtrees by vertices, the ordered list of children gives $T=x(1+T^2/(1-T))$. The distinguished root has more than one child and cannot have exactly two. It must have at least three. Hence its class has series $xT^3/(1-T)$. Changing the index from vertices to $n=\text{vertices}-3$ gives $T^3/[x^2(1-T)]$.

Put $B=1-x^2M$. The Motzkin equation gives $M(B-x)=1$. The tree equation is equivalent to $T(1-T)=x/(1+x)$ with zero constant term. To see that $T=x/B$, observe that $B^2M=(1-x^2 M)M(1-x^2 M)=1+x$, using $BM=1+xM$ and again the Motzkin equation. Therefore $(x/B)(1-x/B)=x(B-x)/B^2=x/(1+x)$. The zero-constant-term solution is unique coefficient by coefficient. Substitution yields

$$
\frac{T^3}{x^2(1-T)}
=\frac{x}{B^2(B-x)}
=\frac{xM}{B^2}=W(x).
$$

This proves the tree interpretation at every index, including the empty count at $n=0$. A related enumeration of constrained Motzkin prefixes identifies two columns with A187306 and A284778. The calculation above starts directly with the planar walk and the undirected degrees of the ordered tree. [Chen, Remark 8](https://cs.uwaterloo.ca/journals/JIS/VOL28/Chen/chen36.pdf)
