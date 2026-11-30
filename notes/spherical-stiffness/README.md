# Nonexistence of spherical m-stiff configurations

A nonempty finite set on the unit sphere in Euclidean dimension D is m-stiff if it lies on at most m parallel hyperplanes and its average agrees with surface measure for every polynomial of degree at most 2m−1. We prove that such a configuration cannot exist for D ≥ 3 and m ≥ 6. This settles the nonexistence assertion in Conjecture 7.1 of Eiichi Bannai, Hirotake Kurihara and Hiroshi Nozaki. Their Theorem 6.1 covers orders 6 through 10. The argument below treats every higher order in every dimension. [Original paper](https://arxiv.org/abs/2504.17184)

The proof uses one prime for each order. A projected configuration would give a polynomial with rational roots. At that prime either a divisibility condition fails, or a differential identity prevents its reduction from splitting. The prime and both tests are independent of the ambient dimension.

## From a spherical design to rational roots

Let the ambient Euclidean dimension be D ≥ 3, m = 2n+e, e ∈ {0,1}, c=e+1/2 and h=D+2n−2+2e. Define

    S_H(T) = Σ_{r=0}^n (-1)^r binom(n,r) ((H/2)_r/(c)_r) T^(n-r).

Here (a)_r is the rising factorial, with (a)_0=1. A stiff configuration requires S_h to split over Q. Indeed, by Borodachov’s [Theorem 6.8](https://doi.org/10.1007/s00010-024-01036-6), as stated in Theorem 3.1 of Bannai–Kurihara–Nozaki, and the proof of their Lemma 2.1, the weights are rational, and the weights are strictly ordered on distinct absolute node values. Thus Galois conjugation preserves the square of each node. The reciprocal squares of the n positive Gegenbauer nodes are the roots of S_h. The coefficients follow either from §3 with its parameter equal to D−2 or by dividing C_m^((D−2)/2)(x)/x^e by its constant term and reversing the polynomial in x². The coefficient of x^{2r} after normalization is (-1)^r binom(n,r) ((D−2)/2+n+e)_r/(c)_r.

**Reflection identity.** S_h(1−T)=(-1)^n S_(2c−h)(T). Expand S_h(1+T). Its coefficient of T^(n-r) is binom(n,r) times the sum of (-1)^l binom(r,l) (h/2)_l/(c)_l over 0≤l≤r, equal to (c−h/2)_r/(c)_r by finite Chu–Vandermonde. An elementary proof of this last identity uses Pascal's recurrence: the sum F_r(a,c) satisfies F_{r+1}(a,c)=F_r(a,c)−(a/c)F_r(a+1,c+1), starting at 1. Substitution of (c−a)_r/(c)_r verifies it.

**Local lemma.** Take a prime p>2n+2e−1 and H∈{h,2c−h}. Suppose p divides H+2(n−j) for 1≤j≤n, and put a=v_p(H+2(n−j)). This quantity is finite and positive. For H=h the integer is D+2m−2−2j>0. For H=2c−h it is 3−D−2j<0. Exactly one numerator factor H+2i, 0≤i<n, is divisible by p; all binomial coefficients and odd denominator factors are units (here n≥3). In ascending degrees, the coefficients of S_H have valuation a for powers 0 through j−1, and valuation 0 for powers j through n. A split S_H has p-integral rational roots by monicity. Its reduction has 0 with multiplicity precisely j, so exactly j of these roots have positive valuation.

For any such root t, let v=v_p(t)>0. The constant term of S_H(t) has valuation a and its term in degree j has valuation jv. Terms in degrees 1,...,j−1 have valuation strictly above a; terms above degree j have valuation strictly above jv. By cancellation a=jv. Hence all j roots have the same valuation v=a/j. Reduce p^{-a}S_H(p^v Y) modulo p. It has just the two terms A Y^j+B with A,B nonzero. Its factorization is a nonzero constant times the product of the j linear factors Y−t_i/p^v modulo p: the other n−j roots are units and their rescaled factors reduce to nonzero constants. Thus the binomial splits over F_p. Because j<p it has j distinct nonzero roots. After division by any one of its roots the normalized roots give all j roots of unity in F_p^×, so j divides p−1. This proof requires no Newton-polygon black box.

**Finite certificate for a degree.** For each h_0∈F_p eliminate the residue if the displayed S_(h_0) fails to split over F_p, or if for some j∈{2,...,n} with j not dividing p−1 one has h_0=−2(n−j) or h_0=2c+2(n−j) in F_p. If all residues are eliminated then every D≥3 is excluded. Code local.py implements this exact test by synthetic division with multiplicity. It uses only the Python standard library. The certificate is unconditional and uses no elliptic curve tables, rank bounds or heuristics.

## Prime choice and the two branches

Write m=2n+e, e=0 or 1. Let p>2n+2e−1 be prime, and let

    N=(p−1)/2−e,       k=N−n.

Assume k≥1 and n>2k+3. All subsequent polynomial calculations take place in F_p, or over its algebraic closure. Let i be the integer in [0,p−1] congruent to −h/2, where h=D+2n−2+2e. Since c=e+1/2 equals −N in F_p, coefficients of f=S_h mod p have the binomial form

    [X^(n-r)] f = (−1)^r binom(i,r) binom(n,r)/binom(N,r).

Set P(X)=Σ_{r=0}^N (−1)^r binom(i,r) X^(N-r). Write (a)_↓k=a(a−1)⋯(a−k+1). Then f=P^(k)/(N)_↓k, by differentiating each monomial. Here ^(k) denotes the kth formal derivative. All denominators are nonzero since 0≤k<N<p.

For i≤N, the two possible indices in the local lemma are i and N−i because 2c−h=−2(N−i) mod p. Hence both positive integers in

    j0=max(n−i,0),       j1=max(i−k,0)

must divide p−1 if the original polynomial splits over the rationals. When j=1 this holds automatically. On this range n−k≤j0+j1≤n. In particular the branch is impossible if

    21(n−k)>10(p−1).

To see this, set M=p−1. We have j0+j1≤n<M/2. Any positive divisor of M strictly below M/2 has the form M/a for a≥3. Two such divisors of sum below M/2 have sum at most 10M/21. Indeed with 3≤a≤b, if a=3 one needs b≥7; if a=4 one needs b≥5; and otherwise the sum is at most 2M/5. One positive divisor alone is at most M/3. This contradicts the inequality. For smaller m, finite.py can instead test every i≤N for this same pair of divisibilities. This costs no searches over ambient dimensions.

## The case i>N

All polynomials in this section have coefficients in the prime field. Write σ=X(X−1), L=NX+i−N, and let P be the truncated binomial defined above. Comparing coefficients using (r+1) binom(i,r+1)=(i−r) binom(i,r) gives

    σP′−LP=C₀,     C₀=(N−i)(−1)^N binom(i,N) ≠ 0.

Indeed, writing bᵣ=(−1)^r binom(i,r), the coefficient of X^(N−r) from the two neighboring terms is (r−i)bᵣ−(r+1)bᵣ₊₁, which vanishes for 0≤r<N. The remaining constant is (N−i)b_N. Nonvanishing follows from N<i<p.

Write gⱼ=P^(j), with g₀=P. Set R₀=1 and define

    Rⱼ₊₁=σRⱼ′+(L−jσ′)Rⱼ,         aⱼ=(j+1)(N−j).

The leading coefficient of Rⱼ is (N)_↓j and its degree is j for 0≤j≤N. Indeed the next leading coefficient is the current one times j+N−2j=N−j. Also Rⱼ₊₁′=aⱼRⱼ. For j=0 this says L′=N. In the inductive step differentiate the recurrence and substitute Rⱼ′=aⱼ₋₁Rⱼ₋₁. The result is aⱼ₋₁Rⱼ+(N−2j)Rⱼ=aⱼRⱼ, since σ″=2.

Differentiating the equation for P exactly j+1 times gives

    σgⱼ₊₂=(L−(j+1)σ′)gⱼ₊₁+aⱼgⱼ.

Consequently Eⱼ=σRⱼgⱼ₊₁−Rⱼ₊₁gⱼ satisfies E₀=C₀ and Eⱼ₊₁=−aⱼEⱼ. To see the recurrence, substitute the displayed equation and the definition of Rⱼ₊₂, then replace Rⱼ₊₁′ by aⱼRⱼ. The constant Eₖ is nonzero since every factor aⱼ with 0≤j<k<N is nonzero.

Put f=gₖ, A=σRₖ, B=Rₖ₊₁ and C=Eₖ. Then

    Af′−Bf=C≠0,       deg f=n,       deg A=k+2,       deg B=k+1.

Here f is the polynomial from the two-branch test multiplied by the nonzero scalar (N)_↓k. Let R=Rₖ. This polynomial has positive degree k and divides both A and A′−B, since A′−B=((k+1)σ′−L)R.

Suppose f splits. The constant identity makes f coprime to f′, hence f divides T=X^p−X. Write T=fG. Differentiating gives f′G≡−1 modulo f, whereas Af′≡C modulo f. Thus CG≡−A modulo f and

    CT=Q f²−A f

for a polynomial Q. Since deg A<n and 2n<p, Q has degree p−2n=2k+2e+1≤2k+3<n. Differentiate the last equality, multiply by A, substitute Af′=Bf+C and cancel f. This gives

    (A Q′+2BQ) f + (2C Q−A(B+A′))=0.

The second term has degree at most 2k+3<n. It follows that 2C Q=A(B+A′) and A Q′+2BQ=0. Differentiating the first identity and substituting in the second gives, after cancellation of A,

    (2B+A′)(B+A′)+A(B′+A″)=0.

Reducing modulo R and using A′≡B shows R divides 6B². But −Bf≡C modulo R, so R divides 6C². A positive-degree polynomial cannot divide this nonzero constant in characteristic p>3. This excludes every i>N.


## All degrees

For m≥396741 use Proposition 6.8 of Pierre Dusart, *Estimates of Some Functions Over Primes without R.H.*, p. 8 ([paper](https://arxiv.org/pdf/1002.0442)). Taking x=m+3, there exists x<p≤x(1+1/(25 log² x))<101x/100. Consequently k≥1, and p−1<42m/41. The latter is exactly 21(n−k)>10(p−1). Also n>2k+3 since 2p<3m+e−4 in this range. Both branches therefore give a contradiction.

For 11≤m≤396740 a standard sieve of Eratosthenes, followed by the two branch tests above, or the direct modular test above, covers every degree. Running python finite.py yields 396516 cases settled by the interval inequality, 198 by the exact divisor test (largest m=1327), and 16 by direct finite-field evaluation. The final 16 (m,p) witnesses are

    (11,19) (12,29) (13,23) (14,23) (15,53) (16,23) (21,29) (22,29)
    (23,29) (25,43) (27,41) (28,41) (29,41) (30,41) (31,37) (32,41).

Thus the direct computation checks finitely many polynomials of degree at most 16 over fields of order at most 53. No elliptic curves or global rational-point computations enter the proof for m≥11.

## Example at order 11

Here n=5 and the prime 19 covers every dimension. Two residues illustrate why the test uses both conditions. For i=2 the polynomial modulo 19 is X³(X²+13X+18). The discriminant of the quadratic is 2 modulo 19, a nonsquare, so the original polynomial cannot have all rational roots. For i=0 the polynomial modulo 19 is X⁵ and splits. A rational splitting would nevertheless force 5 to divide 18 by the valuation argument. The script applies both tests to all 19 residues.

## Reproducing the checks

Run `python finite.py` from this directory. It uses `local.py` for repeated synthetic division over the prime fields. A second implementation, `python finite_bridge_audit.py`, reconstructs the coefficients and retests all 396,730 orders from 11 through 396,740. Both programs use only the Python standard library.

For the subrange from 1,328 through 396,740, 247 explicit prime witnesses also give a Lean certificate. For each integer m in that range the certificate supplies a prime p with m+2<p and 41(p−1)<42m. The theorem in `Interval.lean` converts these inequalities to the degree and divisor inequalities used in the proof. `FiniteFieldObstruction.lean` proves the divisor-sum bound and the differential obstruction in the prime field.

These files use Lean 4.33.1 and the Mathlib revision pinned in this repository. From the repository root run:

```sh
lake env lean notes/spherical-stiffness/FiniteFieldObstruction.lean
lake env lean notes/spherical-stiffness/Interval.lean
lake env lean notes/spherical-stiffness/FiniteIntervals.lean
```

The written proof covers the whole conjectured nonexistence range. The formal reduction has four prerequisites. A separate Lean check proves the fourth, the polynomial data for the high-parameter case. The remaining three concern the previously published small orders, the passage from a spherical design to the rational polynomial and its local divisibility conditions, and prime selection over every order. End-to-end Lean verification of the conjecture remains open.
