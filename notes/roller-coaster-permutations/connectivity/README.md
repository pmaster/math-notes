# Inversion graphs of roller coaster permutations

Netto's Conjecture 2.10 asks whether every roller coaster permutation of length at least four has a connected inversion graph. The Lean theorems prove the result for every length at least five and identify the unique exception at length four, the permutation $2143$. [Netto, master's dissertation, §2.4](https://brunin.me/files/dissertacao_final.pdf)

The score sums the number of monotone runs over every subsequence of length at least three. The maximum ranges over all permutations of the given length. The graph joins an earlier position to a later one precisely when the earlier value is greater. The four-entry calculation uses zero-based values, so $2143$ appears as the list $[1,0,3,2]$.

| Lean theorem | Result |
|---|---|
| `RollerCoaster.inversionGraph_connected_of_max_score` | Every score maximizer on at least five entries has a connected inversion graph. |
| `RollerCoaster.Four.unique_disconnected_maximizer` | Among four-entry permutations, maximizing the same score and having a disconnected inversion graph is equivalent to being the explicit permutation $2143$. |
| `RollerCoaster.Four.maximum_four` | The maximum four-entry score is eleven. |

`Ratio.lean` supplies the score definitions. `ConnectivityExchange.lean` computes the score change on swapping consecutive values. `ConnectivityCut.lean` applies that calculation to both sides of a putative cut. `InversionCut.lean` relates graph connectivity to cuts in the position order. `ConnectivityMain.lean` proves the theorem for arbitrary lengths, and `SharpFour.lean` checks all twenty-four four-entry permutations.

The sources use Lean 4.33.1 and Mathlib. From a matching Lake workspace with Mathlib built, run `bash /path/to/verify-connectivity.sh`. The script compiles every file from source into a fresh temporary directory. The final theorem statements report their transitive axioms in Lean.
