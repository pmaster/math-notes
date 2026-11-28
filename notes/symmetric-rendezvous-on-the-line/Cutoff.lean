import Mathlib

namespace SymmetricRendezvous

/-- The cumulative loss after any finite prefix follows from the fallback strategy. -/
theorem cutoff_bound (R : ℝ) (a p : ℕ → ℝ)
    (h0 : a 0 = 0) (hstep : ∀ n, a (n+1) = a n + p n)
    (hfallback : ∀ n : ℕ, R ≤ a n + ((n : ℝ) + 5) * p n) (m : ℕ) :
    R - a m ≤ 4 * R / ((m : ℝ) + 4) := by
  have h : ∀ n : ℕ, ((n : ℝ) + 4) * (R - a n) ≤ 4 * R := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [hstep]
      push_cast
      nlinarith [hfallback n]
  exact (le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using h m)

/-- A finite mean optimal law with the cutoff bound has a quadratic survival tail. -/
theorem optimal_tail_bound (R : ℝ) (a p : ℕ → ℝ)
    (hR : R ≤ 5) (hp : ∀ n, 0 ≤ p n)
    (hcut : ∀ n : ℕ, R - a n ≤ 4 * R / ((n : ℝ) + 4))
    (hresidual : ∀ n k : ℕ, k ≤ n → ((n : ℝ) - (k : ℝ)) * p n ≤ R - a k)
    {m : ℕ} (hm : 0 < m) : p m ≤ 80 / (m : ℝ)^2 := by
  let k := m / 2
  have hkm : k ≤ m := by dsimp [k]; omega
  have hsmall : 2*k ≤ m := by dsimp [k]; omega
  have hlarge : m ≤ 2*k+1 := by dsimp [k]; omega
  have hs : 2*(k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hsmall
  have hl : (m : ℝ) ≤ 2*(k : ℝ)+1 := by exact_mod_cast hlarge
  have hkpos : 0 < (k : ℝ) + 4 := by positivity
  have hx := hresidual m k hkm
  have hh := (le_div_iff₀ hkpos).mp (hcut k)
  have hprod : ((m : ℝ)/2)*((m : ℝ)/2) ≤
      ((m : ℝ)-(k : ℝ))*((k : ℝ)+4) := by
    apply mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hx hkpos.le, mul_le_mul_of_nonneg_right hprod (hp m)]

/-- A bound using an arbitrarily near-optimal continuation after the cutoff. -/
theorem intrinsic_upper (R : ℝ) (a p : ℕ → ℝ)
    (h0 : a 0 = 0) (hstep : ∀ n, a (n+1) = a n + p n)
    (hfallback : ∀ n : ℕ, R ≤ a n + ((n : ℝ) + R) * p n)
    (m : ℕ) (hm : a m < (m : ℝ)) : R ≤ ((m : ℝ) - 1) * a m / (m - a m) := by
  have h : ∀ n : ℕ, ((n : ℝ) + R - 1) * (R - a n) ≤ (R - 1) * R := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [hstep]
      push_cast
      nlinarith [hfallback n]
  exact (le_div_iff₀ (by linarith)).mpr (by nlinarith [h m])

#print axioms cutoff_bound
#print axioms optimal_tail_bound
#print axioms intrinsic_upper

end SymmetricRendezvous
