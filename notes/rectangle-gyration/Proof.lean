import Mathlib

/-!
# Radius of gyration of square-lattice rectangles
Jensen's weighted coefficients (equations 2, 3 and 15, arXiv:cond-mat/0509714)
and the later coefficient and recurrence conjectures at https://oeis.org/A121782.
-/
namespace OMA.S_oeis_a121782

/-- Sum of squared doubled displacements from the center on a side of length a. -/
def side (a : ℕ) : ℤ := ∑ j ∈ Finset.range (a+1), (2*(j : ℤ)-a)^2

/-- Half-perimeter times the sum per pair of opposite sides. Symmetry places
the boundary vertex centroid at (a/2,b/2). The two corners on each side are
included in side; the other two sides supply their interior vertices. -/
def moment (a b : ℕ) : ℤ :=
  (a+b : ℤ) * (side a + ((b : ℤ)-1)*a^2 + side b + ((a : ℤ)-1)*b^2)

def a (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n-1), moment (i+1) (n-(i+1))

/-- Coefficients of the numerator 2x²(1+x)²(4+x). -/
def numerator : List ℤ := [0,0,8,18,12,2]

/-- Coefficients of (1-x)^6 times the generating series, with negative subscripts zero. -/
def productCoeff (n : ℕ) : ℤ :=
  let b (j : ℕ) := if j ≤ n then a (n-j) else 0
  b 0 - 6*b 1 + 15*b 2 - 20*b 3 + 15*b 4 - 6*b 5 + b 6

end OMA.S_oeis_a121782

open OMA.S_oeis_a121782

private theorem partialSide (d : ℤ) (k : ℕ) :
    3 * ∑ j ∈ Finset.range k, (2*(j : ℤ)-d)^2 =
      2*((k : ℤ)-1)*k*(2*k-1)-6*d*((k : ℤ)-1)*k+3*k*d^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private theorem sideValue (d : ℕ) : 3*side d = (d : ℤ)*(d+1)*(d+2) := by
  rw [side, partialSide]
  push_cast
  ring

private theorem oneRect (u v : ℕ) :
    3*moment u v = (u+v : ℤ)^2*((u+v)^2+2) := by
  unfold moment
  linear_combination ((u : ℤ)+v) * (sideValue u) + ((u : ℤ)+v) * (sideValue v)

private theorem total (n : ℕ) : 3*a n = (n : ℤ)^2*(n-1)*(n^2+2) := by
  cases n with
  | zero => norm_num [a]
  | succ n =>
    simp only [a, Nat.succ_sub_one, Finset.mul_sum]
    calc
      _ = ∑ _i ∈ Finset.range n, ((n : ℤ)+1)^2*(((n : ℤ)+1)^2+2) := by
        apply Finset.sum_congr rfl
        intro i hi
        have le : i+1 ≤ n+1 := by have := Finset.mem_range.mp hi; omega
        rw [oneRect, Nat.cast_sub le]
        push_cast
        ring
      _ = _ := by simp; ring

private theorem high (m : ℕ) : productCoeff (m+6) = 0 := by
  simp [productCoeff, show 1 ≤ m+6 by omega, show 2 ≤ m+6 by omega, show 3 ≤ m+6 by omega,
    show 4 ≤ m+6 by omega, show 5 ≤ m+6 by omega, show 6 ≤ m+6 by omega]
  have hm (j : ℕ) : 3*a (m+j) = ((m : ℤ)+j)^2*((m : ℤ)+j-1)*(((m : ℤ)+j)^2+2) := by
    simpa using total (m+j)
  have h0 := total m
  apply mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0)
  linear_combination hm 6 - 6*hm 5 + 15*hm 4 - 20*hm 3 + 15*hm 2 - 6*hm 1 + h0

theorem RectangleGyration.coefficients : (∀ n : ℕ, 3*a n = (n : ℤ)^2*(n-1)*(n^2+2)) ∧
    (∀ n : ℕ, productCoeff n = numerator[n]?.getD 0) := by
  refine ⟨total, fun n => ?_⟩
  by_cases hn : n < 6
  · interval_cases n <;> decide +kernel
  · obtain ⟨m, rfl⟩ : ∃ m, n = m+6 := ⟨n-6, by omega⟩
    rw [high]
    simp [numerator]
