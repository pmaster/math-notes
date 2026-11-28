import Mathlib

/-!
A small-target estimate on bounded paths implies almost sure late separation.
The bound may have any rate tending to zero. The events may be estimated
using outer probability, so no additional joint measurability is required.
-/

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace SynchronousReflection

theorem separation_of_annular_bounds {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (d : Ω → ℝ≥0 → ℝ)
    (hc : ∀ᵐ ω ∂P, Continuous (d ω))
    (bounds : ∀ R : ℕ, ∃ b : ℕ → ℝ≥0∞, Tendsto b atTop (𝓝 0) ∧ ∀ k : ℕ,
      P {ω | (∀ t, d ω t ≤ R) ∧ ∃ t, d ω t < 1 / ((k : ℝ) + 1)} ≤ b k) :
    ∀ᵐ ω ∂P, ∃ ε : ℝ, 0 < ε ∧ ∀ T : ℝ≥0, ∃ t ≥ T, ε ≤ d ω t := by
  let bad (R : ℕ) := {ω | (∀ t, d ω t ≤ R) ∧
      ∀ k : ℕ, ∃ t, d ω t < 1 / ((k : ℝ) + 1)}
  have hnull (R : ℕ) : P (bad R) = 0 := by
    obtain ⟨b, hlim, hb⟩ := bounds R
    apply le_antisymm _ bot_le
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
    intro k
    refine (measure_mono ?_).trans (hb k)
    intro ω hω
    exact ⟨hω.1, hω.2 k⟩
  have hgood : ∀ᵐ ω ∂P, ∀ R : ℕ, ω ∉ bad R :=
    ae_all_iff.mpr (fun R => ae_iff.mpr (by simpa using hnull R))
  filter_upwards [hc, hgood] with ω hcont hω
  by_contra! h
  obtain ⟨T, hT⟩ := h 1 zero_lt_one
  obtain ⟨s, _, hs⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (0 : ℝ≥0) ≤ T from bot_le)) hcont.continuousOn
  obtain ⟨R, hR⟩ := exists_nat_ge (max 1 (d ω s))
  apply hω R
  constructor
  · intro t
    rcases le_total t T with ht | ht
    · exact (hs ⟨bot_le, ht⟩).trans ((le_max_right _ _).trans hR)
    · exact (hT t ht).le.trans ((le_max_left _ _).trans hR)
  · intro k
    obtain ⟨t, ht⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨t, ht t le_rfl⟩

#print axioms separation_of_annular_bounds

end SynchronousReflection
