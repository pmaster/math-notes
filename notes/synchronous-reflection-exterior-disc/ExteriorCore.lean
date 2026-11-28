import Mathlib

open Filter Set
open scoped Topology ComplexConjugate NNReal

namespace ExteriorDisc

/-- A harmonic coordinate for normal reflection on the exterior of the unit circle. -/
noncomputable def coord (z : ℂ) : ℂ := z + (conj z)⁻¹

theorem coord_radial (z : ℂ) :
    coord z = z * ((1 + (‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
  rw [coord, Complex.inv_def, Complex.normSq_conj, Complex.normSq_eq_norm_sq]
  push_cast
  simp only [RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

theorem norm_coord {z : ℂ} (hz : 1 ≤ ‖z‖) : ‖coord z‖ = ‖z‖ + ‖z‖⁻¹ := by
  have h : ‖z‖ ≠ 0 := by linarith
  rw [coord_radial, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  field_simp

theorem strictMonoOn_radius : StrictMonoOn (fun r : ℝ => r + r⁻¹) (Ici 1) := by
  intro x hx y _ hxy
  change 1 ≤ x at hx
  have hxp : 0 < x := by linarith
  have hyp : 0 < y := lt_trans hxp hxy
  have hprod : 1 < x * y :=
    lt_of_lt_of_le (by linarith : 1 < y) (le_mul_of_one_le_left hyp.le hx)
  have hpos := mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hprod)
  field_simp
  nlinarith

theorem coord_injOn : InjOn coord {z : ℂ | 1 ≤ ‖z‖} := by
  intro z hz w hw h
  have hnorm := congrArg norm h
  rw [norm_coord hz, norm_coord hw] at hnorm
  have heq : ‖z‖ = ‖w‖ := strictMonoOn_radius.injOn hz hw hnorm
  rw [coord_radial z, coord_radial w, heq] at h
  have hpos : 0 < 1 + (‖w‖ ^ 2)⁻¹ := by positivity
  exact mul_right_cancel₀ (by exact_mod_cast hpos.ne') h

theorem coord_distance {z w : ℂ} (hz : 1 ≤ ‖z‖) (hw : 1 ≤ ‖w‖) :
    ‖coord z - coord w‖ ≤ 2 * ‖z - w‖ := by
  have hnz : z ≠ 0 := by rintro rfl; norm_num at hz
  have hnw : w ≠ 0 := by rintro rfl; norm_num at hw
  have hprod : 1 ≤ ‖z‖ * ‖w‖ := one_le_mul_of_one_le_of_one_le hz hw
  have hid : (conj z)⁻¹ - (conj w)⁻¹ = conj (w - z) / (conj z * conj w) := by
    simp only [map_sub]
    field_simp [hnz, hnw]
  calc
    ‖coord z - coord w‖ = ‖(z-w) + ((conj z)⁻¹ - (conj w)⁻¹)‖ := by
      unfold coord
      congr 1
      ring
    _ ≤ ‖z-w‖ + ‖(conj z)⁻¹ - (conj w)⁻¹‖ := norm_add_le _ _
    _ = ‖z-w‖ + ‖z-w‖ / (‖z‖ * ‖w‖) := by
      rw [hid, norm_div, norm_mul, Complex.norm_conj, Complex.norm_conj,
        Complex.norm_conj, norm_sub_rev w z]
    _ ≤ 2 * ‖z - w‖ := by
      linarith [div_le_self (norm_nonneg (z-w)) hprod]

theorem harmonicAt_coord {z : ℂ} (hz : z ≠ 0) :
    InnerProductSpace.HarmonicAt coord z := by
  have hi : AnalyticAt ℂ (fun w : ℂ => w⁻¹) z := analyticAt_id.inv hz
  have ha : InnerProductSpace.HarmonicAt (fun w : ℂ => w) z := analyticAt_id.harmonicAt
  unfold coord
  simpa [Pi.add_def, map_inv₀] using ha.add hi.harmonicAt_conj

/-- The radial derivative of the harmonic coordinate vanishes on the reflecting circle. -/
theorem radial_derivative_zero {z : ℂ} (hz : ‖z‖ = 1) :
    HasDerivAt (fun r : ℝ => coord (r • z)) 0 1 := by
  have hinv : (conj z)⁻¹ = z := by
    rw [Complex.inv_def, Complex.normSq_conj, Complex.normSq_eq_norm_sq, hz]
    simp
  have hexpr (r : ℝ) : coord (r • z) = (r + r⁻¹) • z := by
    simp only [coord, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_inv_rev, hinv,
      Complex.ofReal_add, Complex.ofReal_inv]
    ring
  simp_rw [hexpr]
  have h := ((hasDerivAt_id (1 : ℝ)).add (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0))).smul_const z
  simpa using h

theorem fderiv_coord_apply {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    fderiv ℝ coord z v = v - (conj z ^ 2)⁻¹ * conj v := by
  have hi := (hasDerivAt_inv hz).complexToReal_fderiv
  have hj := Complex.conjCLE.hasFDerivAt.comp z hi
  have h := (hasFDerivAt_id (𝕜 := ℝ) z).add hj
  have heq : (id + (Complex.conjCLE ∘ fun w : ℂ => w⁻¹)) = coord := by
    funext w
    simp [coord, Pi.add_apply]
  rw [heq] at h
  rw [h.fderiv]
  simp [sub_eq_add_neg]

/-- After synchronous increments cancel, the common derivative is complex
multiplication composed with conjugation. -/
theorem shared_increment {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (v : ℂ) :
    fderiv ℝ coord x v - fderiv ℝ coord y v =
      ((conj y ^ 2)⁻¹ - (conj x ^ 2)⁻¹) * conj v := by
  rw [fderiv_coord_apply hx, fderiv_coord_apply hy]
  ring

theorem covariance_columns (q : ℂ) :
    (q * conj 1).re ^ 2 + (q * conj Complex.I).re ^ 2 =
      (q * conj 1).im ^ 2 + (q * conj Complex.I).im ^ 2 ∧
    (q * conj 1).re * (q * conj 1).im +
      (q * conj Complex.I).re * (q * conj Complex.I).im = 0 := by
  constructor <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- A nonvanishing continuous path with arbitrarily late excursions of size one cannot
approach zero along a continuous increasing clock, whether the clock stops or diverges. -/
theorem timeChange_not_tendsto_zero {W : ℝ≥0 → ℂ} (hW : Continuous W)
    (havoid : ∀ t, W t ≠ 0) (hexc : ∀ T, ∃ t ≥ T, 1 ≤ ‖W t‖)
    {A : ℝ≥0 → ℝ≥0} (hA : Continuous A) (hmono : Monotone A) :
    ¬ Tendsto (fun t => W (A t)) atTop (𝓝 0) := by
  intro hzero
  by_cases hb : BddAbove (range A)
  · have hlim := hW.continuousAt.tendsto.comp (tendsto_atTop_ciSup hmono hb)
    exact havoid _ (tendsto_nhds_unique hlim hzero)
  · obtain ⟨T, hT⟩ := eventually_atTop.mp
      ((Metric.tendsto_nhds.mp hzero) 1 zero_lt_one)
    obtain ⟨s, hTs, hs⟩ := hexc (A T)
    obtain ⟨u, hu⟩ : ∃ u, s < A u := by
      by_contra! h
      exact hb ⟨s, by rintro _ ⟨x, rfl⟩; exact h x⟩
    have hTu : T ≤ u := le_of_not_gt fun h => (hmono h.le).not_gt (hTs.trans_lt hu)
    obtain ⟨v, hv, heq⟩ := intermediate_value_Icc hTu hA.continuousOn ⟨hTs, hu.le⟩
    have hlt := hT v hv.1
    simp only [dist_zero_right, heq] at hlt
    exact hs.not_gt hlt

theorem separation_of_timeChange {X Y W : ℝ≥0 → ℂ} {A : ℝ≥0 → ℝ≥0}
    (hX : ∀ t, 1 ≤ ‖X t‖) (hY : ∀ t, 1 ≤ ‖Y t‖)
    (hid : ∀ t, coord (X t) - coord (Y t) = W (A t))
    (hW : Continuous W) (havoid : ∀ t, W t ≠ 0)
    (hexc : ∀ T, ∃ t ≥ T, 1 ≤ ‖W t‖) (hA : Continuous A) (hmono : Monotone A) :
    ¬ Tendsto (fun t => ‖X t - Y t‖) atTop (𝓝 0) := by
  intro hzero
  apply timeChange_not_tendsto_zero hW havoid hexc hA hmono
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (g := fun t => 2 * ‖X t - Y t‖) (fun _ => norm_nonneg _)
  · intro t
    rw [← hid]
    exact coord_distance (hX t) (hY t)
  · simpa using hzero.const_mul 2

end ExteriorDisc
