# An exact Lyapunov coefficient for a nonconvex Laurent family

Peter Master with OpenAI Codex, November 28, 2026.

The exterior coefficient is strictly positive for every nonzero parameter in the family below. Formula (1) expresses it as the spherical area of an explicit region, up to a constant. Members with $1/3<|a|<1$ have nonconvex boundaries and fall outside the [strictly convex theorem](README.md). [Burdzy, Chen and Jones, Conjecture 2.5](https://arxiv.org/pdf/math/0501486)

For $0<|a|<1$, put $f_a(z)=z-a/(3z^3)$. For $|z|,|w|\ge1$,

$$
|f_a(z)-f_a(w)|\ge(1-|a|)|z-w|.
$$

This follows from $|z^{-3}-w^{-3}|\le3|z-w|$. The boundary is therefore a real-analytic Jordan curve, with $f_a'(z)=1+a z^{-4}\ne0$. Its tangent angle has derivative $\Re(1-4a z^{-4}/(1+a z^{-4}))$ in the circle parameter. Taking $a z^{-4}=|a|$ gives a negative derivative for $|a|>1/3$, so this subfamily includes nonconvex obstacles.

On the unit circle,

$$
q(z)=H(z^2),\qquad H(w)=B(w)/w,\qquad B(w)=\frac{w^2+a}{1+\bar a w^2}.
$$

The even function $B$ is a degree-two Blaschke product. For every $t$ in the open unit disk, Rouché's theorem gives a unique simple solution $w=g(t)$ in the disk of $w=tB(w)$. The implicit function theorem and uniqueness give a holomorphic odd function $g$, with $g(0)=0,\ g'(0)=a$. It maps the disk one-to-one onto

$$
\Omega_a=\{w: |w|<1,\ |w|<|B(w)|\},
$$

since the inverse is $w\mapsto w/B(w)$, and a solution cannot have $B(w)=0$. Then the exact formula is

$$
\boxed{\displaystyle
\Lambda(\operatorname{ext} f_a(S^1))
=8\int_{\Omega_a}\frac{dA(w)}{(1+|w|^2)^2}>0 .}
\tag{1}
$$

Here $dA$ is ordinary plane area. To prove (1), use $D(u)=\sum_{k\ge1}k|\widehat u(-k)|^2$. The Abel formula derived below gives

$$
\Lambda=8\pi\lim_{r\uparrow1}\sum_{n\ge1}
\frac{(-1)^{n+1}r^n}nD(H^n),
$$

since $D(H(z^2)^n)=2D(H^n)$. For $n,k\ge1$, Lagrange inversion gives

$$
\widehat {H^n}(-k)=[w^{n-k}]B(w)^n
=\frac nk[t^n]g(t)^k ,
$$

where a coefficient of negative index vanishes. As $g$ is odd, $[t^n]g^k=0$ unless $n\equiv k\pmod2$. Use the area formula for the Dirichlet seminorm on the disk of radius $\sqrt r$ to rewrite the Abel sum as

$$
\begin{aligned}
\sum_{n,k\ge1}(-1)^{n+1}r^n\frac nk
       |[t^n]g^k|^2
&=\frac1\pi\sum_{k\ge1}\frac{(-1)^{k+1}}k
        \int_{|t|<\sqrt r}|(g^k)'(t)|^2\,dA(t)\\
&=\frac1\pi\int_{|t|<\sqrt r}
          \frac{|g'(t)|^2}{(1+|g(t)|^2)^2}\,dA(t).
\end{aligned}
$$

The first rearrangement is absolutely convergent: on $|t|\le\sqrt r$, $|g|\le c_r<1$ and $g'$ is bounded, so the sum of the unsigned Dirichlet bounds converges. The second equality uses $\sum_{k\ge1}(-1)^{k+1}k s^{k-1}=(1+s)^{-2}$. Monotone convergence of the last nonnegative area integral as $r\uparrow1$, followed by the conformal change of variables $w=g(t)$, proves (1). Its strict sign follows from $g'(0)=a\ne0$. The excluded parameter $a=0$ is exactly the disk.

## The Abel formula

On the unit circle put $dK(x,y)=|dx||dy|/|x-y|^2$. For the normalized exterior conformal chart $f$, the squared unit normal is $q(z)=z^2 f'(z)/\overline{f'(z)}$ on the circle. It has degree two. The formula from the paper in these coordinates is

$$
L(q)=-2\pi+\frac1\pi\iint-\log\frac{|q(x)+q(y)|}{2}\,dK(x,y).
$$

Write $D(h)=\sum_{j\ge1}j|\widehat h(-j)|^2$, with normalized Fourier coefficients. For any smooth $h:S^1\to S^1$, Fourier orthogonality and the degree formula give

$$
\iint(1-\Re(h(x)\overline{h(y)}))\,dK
=2\pi^2\sum_{j\in\mathbb Z}|j|\,|\widehat h(j)|^2
=2\pi^2(\deg h+2D(h)).
$$

For $u$ on the circle and $0<r<1$,

$$
\log\frac{1+r}{|1+ru|}
=\sum_{n\ge1}\frac{(-1)^{n+1}r^n}{n}(1-\Re u^n).
$$

The left side increases to the desired logarithm as $r\uparrow1$, since $2r/(1+r)^2$ increases. For each $r<1$, termwise integration is valid by $1-\Re u^n\le n^2(1-\Re u)$. Monotone convergence and the elementary sum of the degree terms give

$$
L(q)=4\pi\lim_{r\uparrow1}\sum_{n\ge1}\frac{(-1)^{n+1}r^n}{n}D(q^n).
\tag{2}
$$

For comparison, negative Fourier coefficients of powers give a related identity for fractional circle energies with power costs in [Martino, Mazowiecka and Schikorra, Proposition 4.1](https://arxiv.org/pdf/2606.15713).
