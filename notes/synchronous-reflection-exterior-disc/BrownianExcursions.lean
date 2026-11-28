import Mathlib
import Mathlib.Probability.BrownianMotion.Basic

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ExteriorDisc

private theorem brownian_bounded_tail_null {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (N K : ℕ) :
    P {ω | ∀ n : ℕ, N ≤ n → |B n ω| ≤ K} = 0 := by
  let μ := gaussianReal 0 1
  let J (n : ℕ) : Set ℝ := {x | ((n + N + 1 : ℕ) : ℝ) * |x| ≤ K}
  have hJ : Antitone J := by
    intro n m hnm x hx
    have hn : n + N + 1 ≤ m + N + 1 := by omega
    exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (abs_nonneg x)) hx
  have hmJ (n : ℕ) : MeasurableSet (J n) := by
    exact measurableSet_le (measurable_const.mul measurable_id.abs) measurable_const
  have hsub : (⋂ n, J n) ⊆ {0} := by
    intro x hx
    by_contra h
    have hpos : 0 < |x| := abs_pos.mpr h
    obtain ⟨n, hn⟩ := exists_nat_gt ((K : ℝ) / |x|)
    have hlt := (div_lt_iff₀ hpos).mp hn
    have hbound := mem_iInter.mp hx n
    change ((n + N + 1 : ℕ) : ℝ) * |x| ≤ K at hbound
    push_cast at hbound
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hpos.le]
  have hsingle : μ {0} = 0 := by
    let _ := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact measure_singleton 0
  apply le_antisymm _ bot_le
  calc
    _ ≤ ⨅ n, μ (J n) := by
      refine le_iInf fun n => ?_
      let r := n + N + 1
      have htime : N ≤ r ^ 2 := by
        have hNr : N ≤ r := by dsimp [r]; omega
        simpa [pow_two] using hNr.trans (Nat.le_mul_self r)
      have hmeas : MeasurableSet {x : ℝ | |x| ≤ K} :=
        measurableSet_le measurable_id.abs measurable_const
      have hscale : μ.map (fun x : ℝ => (r : ℝ) * x) = gaussianReal 0 ((r : ℝ≥0)^2) := by
        rw [show μ = gaussianReal 0 1 from rfl, gaussianReal_map_const_mul, mul_zero, mul_one]
        congr 1
      calc
        _ ≤ P {ω | |B ((r : ℝ≥0)^2) ω| ≤ K} := by
          apply measure_mono
          intro ω hω
          simpa using hω (r ^ 2) htime
        _ = gaussianReal 0 ((r : ℝ≥0)^2) {x : ℝ | |x| ≤ K} :=
          (hB.hasLaw_eval _).measure_eq hmeas
        _ = μ (J n) := by
          rw [← hscale, Measure.map_apply (by fun_prop) hmeas]
          congr 1
          ext x
          simp [J, r, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) + N + 1 by positivity)]
    _ = μ (⋂ n, J n) := (hJ.measure_iInter (fun n => (hmJ n).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩).symm
    _ ≤ μ {0} := measure_mono hsub
    _ = 0 := hsingle

/-- Almost every Brownian sample has arbitrarily large excursions at arbitrarily late integer
times. Only its one-time Gaussian marginals are used. -/
theorem ae_brownian_integer_excursions {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ K N : ℕ, ∃ n : ℕ, N ≤ n ∧ (K : ℝ) < |B n ω| := by
  refine ae_all_iff.mpr fun K => ae_all_iff.mpr fun N => ?_
  rw [ae_iff]
  simpa only [not_exists, not_and, not_lt] using brownian_bounded_tail_null hB N K

/-- The same almost-sure event works for every real translation, time cutoff and threshold. -/
theorem ae_brownian_translated_excursions {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ a R : ℝ, ∀ T : ℝ≥0, ∃ t ≥ T, R < |a + B t ω| := by
  filter_upwards [ae_brownian_integer_excursions hB] with ω hω
  intro a R T
  obtain ⟨K, hK⟩ := exists_nat_gt (R + |a|)
  obtain ⟨N, hN⟩ := exists_nat_ge T
  obtain ⟨n, hn, hlarge⟩ := hω K N
  refine ⟨n, hN.trans (by exact_mod_cast hn), ?_⟩
  have htriangle := abs_sub (a + B n ω) a
  rw [add_sub_cancel_left] at htriangle
  linarith

/-- A single Brownian real component gives the required excursions for complex paths,
regardless of the imaginary coordinate. -/
theorem ae_planar_translated_excursions {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (V : ℝ≥0 → Ω → ℝ) :
    ∀ᵐ ω ∂P, ∀ a : ℂ, ∀ R : ℝ, ∀ T : ℝ≥0, ∃ t ≥ T, R < ‖a + (⟨B t ω, V t ω⟩ : ℂ)‖ := by
  filter_upwards [ae_brownian_translated_excursions hB] with ω hω
  intro a R T
  obtain ⟨t, ht, hr⟩ := hω a.re R T
  exact ⟨t, ht, hr.trans_le (Complex.abs_re_le_norm (a + (⟨B t ω, V t ω⟩ : ℂ)))⟩

end ExteriorDisc
