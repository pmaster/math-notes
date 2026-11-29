# Mathematics notes

Research by Peter Master with OpenAI Codex. The notes link to the original questions, give the arguments, and state which conclusions have been checked in Lean.

## Probability

- [Approximating symmetric rendezvous on the line](notes/symmetric-rendezvous-on-the-line/) proves that the best independent repeated blocks of length $n$ approximate the unrestricted value to within $O(1/n)$. An exact 24-step policy gives an upper bound of 4.252998014.
- [A sharp lower threshold for online permutation embedding](notes/online-permutation-embedding/) answers Question 1.8 of Altschuler, Dubroff and Tikhomirov. The tail bound applies to every prescribed pattern and every online algorithm. A second proof gives the corresponding asymptotic median threshold for finite permutation hosts. [Archived version 1.0](https://doi.org/10.5281/zenodo.24629454)
- [An upper bound for random permutation universality](notes/random-permutation-universality/) proves simultaneous containment of all length-$k$ patterns with high probability above $0.50568k^2$. The note explains how it uses Altschuler, Dubroff and Tikhomirov’s online bound, and credits Adam Ever-Hadani’s earlier obstruction and monotone-inflation result.
- [A rectifiable curve through two Brownian frontiers](notes/brownian-frontier-intersections/) answers Christopher Bishop’s Question 18. Almost surely, the common boundary of any two distinct complementary components of a planar Brownian trace has upper box dimension at most $3/4$ when nonempty and lies in a finite-length curve. [Archived version 1.0](https://doi.org/10.5281/zenodo.24629946)
- [Synchronous reflected Brownian motions outside a disc](notes/synchronous-reflection-exterior-disc/) proves that particles started from distinct points come arbitrarily close and separate arbitrarily far, almost surely. The same result holds outside every nondegenerate ellipse. Lean verifies almost-sure nonconvergence for every exterior disc, starting from the two reflected processes and their common Brownian driver. [Full Lean proof](notes/synchronous-reflection-exterior-disc/Nonconvergence.lean) [Archived version 1.0](https://doi.org/10.5281/zenodo.24630278)
- [The exterior Lyapunov coefficient vanishes exactly for ellipses](notes/exterior-lyapunov-inequality/GlobalExteriorLyapunov.md) proves Burdzy, Chen and Jones’s Conjecture 2.5 for every smooth simply connected planar obstacle, and characterizes the minimizers of the corresponding circle energy in every positive degree. A separate formula gives strict positivity for a [Laurent family with nonconvex members](notes/exterior-lyapunov-inequality/LaurentFamily.md).
- [Excursion angles outside discs and ellipses](notes/synchronous-reflection-exterior-disc/AngleMeasure.md) gives a direct derivation of Virág’s ellipse coefficient. Equality in the squared-sine bound characterizes ellipses among smooth simply connected obstacles.
- [Shy couplings and deterministic maps](notes/rigid-shy-couplings/) constructs a stepped domain that admits a shy coupling of reflected Brownian motions, while every pair related by a measurable function of the current position approaches arbitrarily closely. The probabilistic argument is written out. Lean checks the auxiliary results identified in the note.

## Complex analysis

- [Taylor-interpolating Blaschke products at the boundary](notes/blaschke-taylor-boundary/) gives an explicit Schur function whose finite Blaschke interpolants have constant error two at a point on a unimodular arc. Lean verifies the counterexample with terminal phase fixed at $+1$.

## Number theory

- [Digits in palindromic prime pairs](notes/palindromic-prime-pairs/) proves the two digit restrictions in Mathphile's question and reduces the open finiteness question to a four-digit alphabet.
- [A greedy permutation defined by coprimality](notes/greedy-coprime-permutation/) proves that every positive integer occurs once in OEIS A400792.
- [The unique nondeficient term in A387724](notes/prime-power-divisor-sums/) identifies 6 and proves a strict shifted-divisor-sum inequality for every other term.
- [Decimal remainder numbers](notes/decimal-remainder-numbers/) proves that OEIS A284814 vanishes from index 15 onward.
- [Geodesics between highly composite numbers](notes/highly-composite-geodesics/) gives consecutive records of normalized capacity $351/704$, refuting both of Mantovanelli’s half-capacity conjectures.

## Combinatorics, geometry and topology

- [Counting the base-nine Kaprekar fixed points](notes/base-nine-kaprekar/)
- [Fixed points of the base-six Kaprekar map](notes/base-six-kaprekar/)
- [Exactly one marked point in a 132-avoiding permutation](notes/one-marked-point/)
- [Color changes in a staircase](notes/staircase-color-changes/) classifies the edge cuts in three-color triangular arrays and proves the formulas in OEIS A194772.
- [Isoscent sequences with three and four ascents](notes/isoscent-ascent-counts/)
- [Distinct third differences of six bounded integers](notes/third-differences-six/) derives the generating function of OEIS A228262 from a graded affine monoid.
- [Repeated letters in a growing alphabet](notes/words-with-separated-repeats/) proves the asymptotic formula in OEIS A269487 by bounding the probability of two conflicting repetitions.
- [A perimeter identity for the radius of gyration of lattice rectangles](notes/rectangle-gyration/)
- [Two generating functions and two counterexamples for bottleneck-Monge matrices](notes/bottleneck-monge/)
- [The generating function for four-leaf mobiles](notes/four-leaf-mobiles/)
- [Four finite array counts](notes/four-array-counts/) proves the Hardin and Barker formulas for nine-letter sliding medians, three overlapping six-cell windows, distance-two colorings and connected four-color rectangles.

- [Two recurrences for Kimberling’s lattice paths](notes/kimberling-walk-recurrences/)
- [Minimal recurrence orders for banded derangements](notes/banded-derangements/)
- [Revealing one digit to determine $n$ others](notes/magician-digit-protocol/) gives a protocol for every base $b\le 2n$ and proves that, when $n=1$, only base two works.
- [A generating function for fixed rows of reduced Kronecker coefficients](notes/kronecker-row/)
- [Counting odd stacks in secondary structures](notes/odd-stacks/)
- [The recurrence for the binomial Motzkin sum A344502](notes/motzkin-binomial/)
- [The four-term Ulam sequence has period 73 in its gaps](notes/four-term-ulam/)
- [An in-place coefficient algorithm for a rational basis](notes/rational-basis-algorithm/)
- [An in-place algorithm for labeled series-reduced mobiles](notes/series-reduced-mobile-algorithm/)
- [The starting index of Mathar's recurrence for A239230](notes/oeis-a239230/)
- [Matroid basis weights in cyclic groups of order $4q$](notes/matroid-basis-weights/) proves the Schrijver–Seymour stabilizer bound for every odd prime $q$ and every finite matroid.
- [Two questions on roller coaster permutations](notes/roller-coaster-permutations/) characterizes the maximizers after one deletion and proves the successive all-subsequence maxima have ratio tending to two.
- [Finite tests for matroid basis weights](notes/matroid-basis-weights/finite-tests/) bounds the rank and corank of a counterexample minor by $k(k+1)/2$ for $k$ attainable sums. It also gives a decision procedure over all abelian groups for any fixed number of label classes.
- [Upper bounds for ternary caps](notes/ternary-cap-dimension-eight/upper-bounds/) proves that a ternary cap has at most 763, 2,050 and 5,569 points in dimensions eight, nine and ten, respectively. The [short dimension-eight proof](notes/ternary-cap-dimension-eight/) includes an enumerated certificate for its 884 possible hyperplane profiles.
- [A 680-dimensional code for the seven-cycle](notes/seven-cycle-shannon-capacity/) improves Leo Tang’s code and certifies a capacity greater than $3.25883902501314513$. Previously reported bounds include Röhrig’s $3.25883916095583330$ in 680 dimensions and the November 26 certificate giving $3.258840600867091819$ in 700 dimensions.
- [The growth rate of square cuts](notes/square-cut-growth/) proves existence of the exponential growth constant for equal-area, equal-perimeter lattice cuts counted up to square symmetries.
- [Three-branch-point covers](notes/three-branch-point-covers/) gives transitive permutation witnesses for all 8,656 admissible triples of first two orders 2 and 3 in degrees 32 through 36, together with constructions in unbounded degree. Lean also verifies the complete degree-32 case.
- [Transitive triples with few short cycles](notes/three-branch-point-covers/asymptotic-transitive-triples.md) gives a uniform asymptotic count for three prescribed symmetric-group conjugacy classes. A bound on short cycles and a reciprocal-sum condition suffice.
- [Connected covers with cusp widths 7 and 8](notes/three-branch-point-covers/heptagons-and-octagons/) characterizes the admissible data in every degree when both widths occur and the order-two and order-three branches each have a fixed point. The construction uses 31 starting diagrams and seven reusable pieces.
- [Completion identities for reloids](notes/reloid-completions/) classifies Victor Porton’s five proposed identities. The first three fail and the last two hold for arbitrary types.
- [Fair Hamiltonian paths in Cayley graphs](notes/fair-hamiltonian-paths/) constructs a finite multiset of directed Hamiltonian paths with equal coverage of every arc in a finite Dedekind group’s Cayley graph. A corollary gives equal edge coverage for conjugation-invariant, inverse-closed generating sets of finite nilpotent groups.
- [Orbital graph polynomials](notes/orbital-graph-polynomials/) gives an independent 48-vertex certificate for a question of Melanie Gerling. The Omega Institute had already exhibited a counterexample on a connected star.

## Checking the Lean proofs

The project uses Lean 4.33.1. The Lake manifest pins Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. With Elan and Python 3.10 or later, run these commands from the repository root.

```sh
lake exe cache get
python check_lean.py
```

The script builds the proof modules, checks each conclusion against its statement, reports its axiom dependencies, and replays the auxiliary Lean files for the probability notes. The [statement modules](OMAStatements/) preserve the original theorem signatures, including their declaration placeholders. Each [completed proof](MathNotes/) uses the original name `OMA.solution` or `OMA.disproof` in its own module, so the checker imports one proof at a time. The checker accepts only `propext`, `Classical.choice`, and `Quot.sound` as dependencies of those conclusions. Run `lake build +MathNotes.GreedyCoprime`, for example, to build one proof.

The [degree-32 certificate](notes/three-branch-point-covers/lean/) has its own instructions for generating and checking its 874 witnesses. Each note with a separate numerical check includes a command for that check.
