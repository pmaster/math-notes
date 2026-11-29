import Mathlib.Tactic.Ring
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The in-place rational-basis coefficient algorithm for A208832

MathOverflow question 482170, https://mathoverflow.net/q/482170 (CC BY-SA 4.0).
The running value in the inner loop is carry and the entry saved on each pass
is the first entry of the resulting row. Taking a finite sum through n suffices
to evaluate the coefficient of degree n in the formal expansion.
-/

namespace OMA.S_mo_482170

open PowerSeries
noncomputable section

def carry (i : ℕ) (r : ℕ → ℚ) : ℕ → ℚ
  | 0 => r 0
  | q + 1 => r (q + 1) + i * carry i r q

def row : ℕ → ℕ → ℚ
  | 0 => fun _ => 1
  | i + 1 => fun q => row i (q + 1) + 2 * (i + 1 : ℕ) * carry (i + 1) (row i) q

def a : ℕ → ℚ
  | 0 => 1
  | n + 1 => row n 0

def weight (i : ℕ) : PowerSeries ℚ :=
  (1 - C (i : ℚ) * X) * (1 + C (i : ℚ) * X)⁻¹

def basis (k : ℕ) : PowerSeries ℚ := ∏ j ∈ Finset.range k, weight (j + 1)

end
end OMA.S_mo_482170


open PowerSeries
open OMA.S_mo_482170

namespace RationalBasisProof
noncomputable section

def F (k : ℕ) : PowerSeries ℚ := mk (row k)

private lemma row_link (k : ℕ) :
    (1 + C ((k+1 : ℕ) : ℚ) * X) * F k =
    (1 - C ((k+1 : ℕ) : ℚ) * X) * (C (row k 0) + X * F (k+1)) := by
  let t := ((k+1 : ℕ) : ℚ)
  change (1 + C t * X) * F k = (1 - C t * X) * (C (row k 0) + X * F (k+1))
  rw [add_mul, one_mul, sub_mul, one_mul, mul_assoc, mul_assoc]
  ext n
  cases n with
  | zero => simp [F, coeff_zero_eq_constantCoeff_apply, t]
  | succ n =>
    simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_C,
      Nat.succ_ne_zero, if_false, zero_add]
    cases n with
    | zero =>
      simp [F, coeff_zero_eq_constantCoeff_apply, row, carry, t]
      <;> ring
    | succ n =>
      simp only [map_add, coeff_C, Nat.succ_ne_zero, if_false, zero_add, coeff_succ_X_mul,
        F, coeff_mk, row, carry, t]
      ring

private lemma weighted (k : ℕ) :
    F k = weight (k+1) * (C (row k 0) + X * F (k+1)) := by
  let d : PowerSeries ℚ := 1 + C ((k+1 : ℕ) : ℚ) * X
  have hd : constantCoeff d ≠ 0 := by simp [d]
  calc
    F k = d⁻¹ * (d * F k) := by rw [← mul_assoc, PowerSeries.inv_mul_cancel d hd, one_mul]
    _ = _ := by rw [show d * F k = _ from row_link k]; unfold weight; ring

private lemma telescopes (n : ℕ) :
    1 + X * F 0 = (∑ k ∈ Finset.range (n+1), C (a k) * (X : PowerSeries ℚ)^k * basis k)
      + X^(n+1) * (basis n * F n) := by
  induction n with
  | zero => simp [a, basis]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hb : basis (n+1) = basis n * weight (n+1) := Finset.prod_range_succ _ _
    rw [weighted n, hb]
    rw [show a (n+1) = row n 0 from rfl, pow_succ (X : PowerSeries ℚ) (n+1)]
    ring

end
end RationalBasisProof

theorem OMA.S_mo_482170.main : ∀ n : ℕ, coeff n
    (∑ k ∈ Finset.range (n + 1), C (a k) * (X : PowerSeries ℚ)^k * basis k) = 1 := by
  intro n
  have H := congrArg (coeff (R := ℚ) n) (RationalBasisProof.telescopes n)
  simp only [map_add, coeff_X_pow_mul', Nat.not_succ_le_self, if_false, add_zero] at H
  rw [← H]
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n => simp [coeff_succ_X_mul, RationalBasisProof.F, coeff_mk, row, coeff_one]

