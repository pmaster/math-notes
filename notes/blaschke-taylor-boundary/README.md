# Taylor-interpolating Blaschke products can fail to converge on an arc

Peter Master with OpenAI Codex

MathOverflow 490333 asks whether Carathéodory's approximation by finite Blaschke products remains locally uniform up to an open arc on which a Schur function extends with modulus one, when the approximants match its first $n$ Taylor coefficients. The answer is **no**, even with the same terminal Schur parameter $+1$ for every approximant. In the example below, $B_n(1)=1$ for all $n$, while $f(1)=-1$. [Original question](https://mathoverflow.net/questions/490333)

## The function and its arc

Put $a=-1/\sqrt{2}$ and use the principal square root in

$$
s(z)=\sqrt{1+z^2},\qquad
f(z)=\frac{2a}{1-z+s(z)}.
$$

For $|z|<1$, the number $1+z^2$ has positive real part. This is also true near $1$, so $s$ is analytic on the disk and near $1$. Its denominator in the formula for $f$ cannot vanish. If $s(z)=z-1$, squaring gives $z=0$, where $s(0)=1$. Direct substitution gives $f(0)=a$ and $f(1)=-1$. Using $s(z)^2=1+z^2$ and $2a^2=1$ gives

$$
f(z)-a=z f(z)(1-a f(z)).
$$

If $|f(z)|=1$, then $|f(z)-a|=|1-af(z)|>0$ because $a$ is real and $|a|<1$. The identity forces $|z|=1$. Since $|f(0)|<1$ and the disk is connected, $|f(z)|<1$ throughout the disk.

For $|z|=1$, write $w=f(z)$ and square the moduli in the identity. Expansion gives

$$
0=|w-a|^2-|w|^2|1-aw|^2
=(1-|w|^2)\bigl(a^2(1+|w|^2)-2a\operatorname{Re}w\bigr).
$$

At $z=1$ the last factor equals $2a^2+2a=1-\sqrt{2}$. By continuity it remains nonzero on an open arc about $1$. Thus $f$ is holomorphic across this arc and has modulus one there.

## The interpolants

Define

$$
T_z(w)=\frac{a+zw}{1+azw},\qquad B_0(z)=1,\qquad B_{n+1}(z)=T_z(B_n(z)).
$$

Multiplication by $z$ takes a finite Blaschke product of degree $n$ to one of degree $n+1$. Postcomposition with the disk automorphism $w\mapsto(a+w)/(1+aw)$ preserves that degree. Induction gives a finite Blaschke product of degree $n$ for every $n$. The terminal value $B_0=1$ is fixed once and for all.

In the disk the equation above says $f(z)=T_z(f(z))$. Subtracting the two fractions yields

$$
B_{n+1}(z)-f(z)
=\frac{z(1-a^2)\,[B_n(z)-f(z)]}
{(1+az B_n(z))(1+az f(z))}.
$$

The denominator is nonzero in the disk. Each step adds a factor of $z$ to the difference, hence $B_n^{(j)}(0)=f^{(j)}(0)$ for all $0\leq j<n$. The order-$n$ Schwarz lemma applied to $(B_n-f)/2$ gives $|B_n(z)-f(z)|\leq2|z|^n$, so the approximants converge uniformly on every compact subset of the open disk.

At $z=1$, however, $T_1(1)=1$. Therefore $|B_n(1)-f(1)|=2$ for every $n$. The singleton $F=\{1\}$ is a compact set of the kind in the question.

The interpolation constraints alone leave the terminal unimodular Schur parameter free. For example, with $f=0$ every $e^{i\theta}z^n$ satisfies the degree and Taylor conditions. The counterexample above uses a single normalization throughout. For any other prescribed terminal phase $\tau$, multiplying both $f$ and the $B_n$ by $\tau$ gives the same failure, now with terminal phase $\tau$. The question separately describes an existence theorem for suitably chosen approximating products.

## Even freely chosen phases can fail

The original question allows any relatively open subset $U$ of the circle. On a union of three arcs there is a stronger counterexample. For the single function $g(z)=f(z^3)$, **every choice** of Taylor-interpolating finite Blaschke products fails to converge uniformly on the same compact set, even when the terminal phase varies with the degree.

To see why this accounts for every choice, recall the forward Schur step

$$
S h(z)=\frac{h(z)-h(0)}{z(1-\overline{h(0)}h(z))}.
$$

The removable value is used at zero. If two Schur functions with common value $b$ of modulus less than one differ by $O(z^n)$ at zero, their forward steps differ by $O(z^{n-1})$. This follows by subtracting the fractions, since both remaining denominator factors have value $1-|b|^2$ at zero. For a nonconstant finite Blaschke product, postcomposition with the indicated disk automorphism preserves its degree, and division by its zero at the origin reduces its degree by one.

The equation for $f$ gives $Sg=z^2g$, $S^2g=zg$ and $S^3g=g$. Its Schur parameters therefore repeat $a,0,0$. If a Blaschke product of degree at most $n$ matches the first $n$ Taylor coefficients of $g$, the preceding difference formula forces its first $n$ parameters to agree. It cannot terminate before step $n$, since termination would give a constant of modulus one at a step whose prescribed parameter has modulus less than one. After step $n$ its degree is zero, so the remaining value is a phase $\tau$. Reversing the steps, every interpolant at degree $n=3k+2$ has the form

$$
B(z)=T_{z^3}^{\,k}\bigl(T_{z^2}(\tau)\bigr),\qquad |\tau|=1,
$$

where the superscript means iteration in the variable $w$ with $z$ fixed.

Take $z^3=e^{i\theta}$ with $|\theta|<\pi/2$. Both fixed points of $T_{e^{i\theta}}$ have modulus one. Indeed, writing $v=e^{i\theta/2}w$ in the fixed-point equation gives

$$
v^2-2i\sigma v-1=0,\qquad \sigma=\sin(\theta/2)/a,\qquad |\sigma|<1.
$$

The solution $u(\theta)$ corresponding to $v=+\sqrt{1-\sigma^2}+i\sigma$ equals $1$ at zero. The other solution is $f(e^{i\theta})$ because it equals $-1$ at zero, continues across the whole arc, and the roots never meet there. For this continuation, $1+e^{2i\theta}=2\cos\theta\,e^{i\theta}$ stays off the branch cut. The distance between the two roots is $2\sqrt{1-\sigma^2}$.

Choose $z=\omega e^{i\theta/3}$ with $\omega^3=1$. If $\tau=z u(\theta)$, then $z^2\tau=z^3 u(\theta)$. Consequently $T_{z^2}(\tau)=T_{z^3}(u(\theta))=u(\theta)$, so $B(z)=u(\theta)$ for every $k$. The phase $zu(\theta)$ equals $\omega e^{i\psi(\theta)}$, where

$$
\psi(\theta)=-\theta/6+\arcsin\!\bigl(\sin(\theta/2)/a\bigr).
$$

This continuous odd function tends to $-7\pi/12$ as $\theta\uparrow\pi/2$. Choose a fixed $0<\theta_0<\pi/2$ with $\psi(\theta_0)<-\pi/3$. By the intermediate value theorem its image on $[-\theta_0,\theta_0]$ contains $[-\pi/3,\pi/3]$. Rotating that interval of phases by the three cube roots of unity covers the circle. Thus every $\tau$ is exceptional at some point of

$$
K=\{\omega e^{i\theta/3}:\omega^3=1,\ |\theta|\leq\theta_0\}.
$$

This compact set lies in the open union of the three unimodular arcs of $g$. For every $k$ and every permissible interpolant at degree $3k+2$,

$$
\sup_{z\in K}|B(z)-g(z)|
\ \geq\ 2\sqrt{1-2\sin^2(\theta_0/2)}>0.
$$

The fixed points of the same Schur transformation occur in W. J. Thron's analysis of truncation errors for limit-periodic algorithms with zero terminal value. [Thron, SIAM Journal on Mathematical Analysis 25 (1994), 733–748](https://doi.org/10.1137/S0036141091222012)

## Lean verification

The [Lean proof](../../MathNotes/BlaschkeBoundary.lean) constructs the rational inner functions, bounds their degrees, proves the identities of all the specified derivatives, and disproves uniform convergence on the singleton. The [statement](../../OMAStatements/S_mo_490333.lean) records the universal question. From the repository root, run `lake exe cache get` and `lake build +MathNotes.BlaschkeBoundary`. The disproof uses only `propext`, `Classical.choice`, and `Quot.sound`.
