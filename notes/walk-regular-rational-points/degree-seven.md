# A degree-seven reciprocity obstruction

Let x,y,z be a primitive integer point on h₇ = 0. Then 3 divides xyz. For a nontrivial point, writing S=x+y+z and R=xyz, one has v₃(S)=1+v₃(R). In particular 9 divides S. The argument below concerns degree seven only.

Put P=xy+yz+zx. Direct expansion gives

    0 = S C + 3 P² R,
    C = S⁶ − 6S⁴P + 5S³R + 10S²P² − 12SPR − 4P³ + 3R².

At a nonzero point with R≠0, S R is negative. To see this, permute and change the common sign so that x,y are positive. Three positive coordinates give h₇>0. If z<0 and S≤0, then P=S(x+y)−x²−xy−y²<0 and R<0. Changing all three coordinate signs gives elementary symmetric functions −S, P and −R. The coefficient of degree seven in 1/(1−(−S)t+Pt²−(−R)t³) is strictly positive: every term is nonnegative and the term using two quadratics and one cubic is positive. Thus S>0 and R<0. The product S R is independent of these permutations and sign changes.

Assume that 3 does not divide R. For every prime q≡3 mod 4 the valuation of S R is even. For q>3, define B(y,z)=(y²+z²)(y⁴+z⁴). Over the residue field B vanishes only when y=z=0, since −1 is a quadratic nonresidue. The recurrence

    h₇(x,y,z) = x h₆(x,y,z) + (y+z) B(y,z)

therefore shows that q|R implies q|S. If q|S the symmetric equation gives P R=0 modulo q. The residues P and R cannot both vanish: the three coordinates would then be roots of T³ and hence all zero, contradicting primitivity. Thus C≡−4P³+3R² is a unit. Taking valuations in the symmetric equation gives v_q(S R)=2v_q(P)+2v_q(R). If q does not divide S, neither S nor R contributes.

At q=3 direct reduction, with all coordinates units, forces their three residues to be equal, whence both S and P are divisible by 3. Then C/3≡R² modulo 3 is a unit. The equation S(C/3)=−P²R again gives even valuation of S R. By the sum-of-two-squares theorem, −S R is a sum of two integer squares.

An independent calculation at 2 contradicts this conclusion. Reduction modulo 8 shows that a primitive point has exactly one even coordinate, say x. Write A=h₆(x,y,z) and B=B(y,z). Odd y,z give B=4(1+4t) for some integer t. Reducing h₇=0 modulo 4 gives 4|x and yz A≡3 modulo 4. In fact A≡3 if y≡z modulo 4, and A≡1 otherwise. The identity xA=−(y+z)B implies

    (−S R)A² = (2(y+z))² N,
    N = yz(1+4t)(A−B) ≡ 3 mod 4.

Here y+z≠0 because 3|S and 3∤x. An equation u²+v²=N w² with w≠0 is impossible: reduction modulo 4 forces u,v,w even and division by 4 gives infinite descent. This proves 3|R.

Once 3|R, the factor identity above gives 3|S. Thus P is a unit modulo 3, as otherwise S,P,R all vanish modulo 3. Now C≡−4P³ modulo 3 is a unit and comparison of valuations gives the stated exact formula.

The excluded all-units branch is nonempty over the 3-adic integers. For x=y=1 and z=1+3t the polynomial h₇/9 is

    243t⁷+729t⁶+972t⁵+756t⁴+378t³+126t²+28t+4.

It reduces to t+1 modulo 3 and has a simple root there, which lifts by Hensel's lemma. Thus the exclusion uses the global prime conditions. The remaining branch includes the three trivial rational points. The argument does not determine the full degree-seven rational locus or address degrees above seven.
