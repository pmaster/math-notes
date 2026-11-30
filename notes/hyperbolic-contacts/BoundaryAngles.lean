import Mathlib

namespace HyperbolicPenny.BoundaryAngles

open Real

/-- The reciprocal endpoint factors have sum at most two. -/
theorem reciprocal_factors {g g' r : ℝ} (hg : 0 < g)
    (hlo : 1 - r ≤ g) (hhi : g ≤ 1 + r) (hprod : g * g' = 1 - r ^ 2) :
    g + g' ≤ 2 := by
  have hquad := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlo) (sub_nonpos.mpr hhi)
  apply (mul_le_mul_iff_right₀ hg).mp
  nlinarith

/-- Real and imaginary parts of the two endpoint factors give the two sine identities. -/
theorem endpoint_sine_identities {t u j h r g g' : ℝ}
    (hr : sin h = r)
    (h₁ : g * cos j = 1 - r * sin t) (h₂ : g * sin j = r * cos t)
    (h₃ : g' * cos j = 1 + r * sin u) (h₄ : g' * sin j = r * cos u) :
    g * sin (h - j) = r * (1 - cos (t - h)) ∧
    g' * sin (h - j) = r * (1 - cos (u + h)) := by
  rw [sin_sub, cos_sub, cos_add, hr]
  constructor
  · linear_combination r * h₁ - cos h * h₂
  · linear_combination r * h₃ - cos h * h₄

/-- Loss in the signed area of one edge bounds both endpoint direction errors. -/
theorem edge_loss {t u j h r g g' : ℝ}
    (hr : 0 ≤ r) (hg : 0 < g) (hj : j ≤ h)
    (hlo : 1 - r ≤ g) (hhi : g ≤ 1 + r) (hprod : g * g' = 1 - r ^ 2)
    (h₁ : g * sin (h - j) = r * (1 - cos (t - h)))
    (h₂ : g' * sin (h - j) = r * (1 - cos (u + h))) :
    r * ((1 - cos (t - h)) + (1 - cos (u + h))) ≤ 2 * h - 2 * j := by
  have hsum := reciprocal_factors hg hlo hhi hprod
  have hsin : 0 ≤ sin (h - j) := by
    apply nonneg_of_mul_nonneg_right _ hg
    rw [h₁]
    exact mul_nonneg hr (sub_nonneg.mpr (cos_le_one _))
  calc
    _ = (g + g') * sin (h - j) := by linarith only [h₁, h₂]
    _ ≤ 2 * sin (h - j) := mul_le_mul_of_nonneg_right hsum hsin
    _ ≤ 2 * h - 2 * j := by linarith [Real.sin_le (sub_nonneg.mpr hj)]

/-- A principal representative of the difference gives a bound for both endpoint cosines. -/
theorem vertex_cosine_pair (x y D : ℝ) (hD₀ : 0 ≤ D) (hDπ : D ≤ π)
    (hdiff : cos (x - y) = cos D) :
    cos x + cos y ≤ 2 * cos (D / 2) := by
  have hhalf : 0 ≤ cos (D / 2) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hdouble : cos D = 2 * cos (D / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul, show 2 * (D / 2) = D by ring]
  rw [cos_sub] at hdiff
  have hsquare : (cos x + cos y) ^ 2 + (sin x + sin y) ^ 2 =
      (2 * cos (D / 2)) ^ 2 := by
    nlinarith [sin_sq_add_cos_sq x, sin_sq_add_cos_sq y]
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg (sin x + sin y)]) (by positivity)

/-- The arccosine of the cosine is the nonnegative angular distance modulo two pi. -/
theorem vertex_loss (x y : ℝ) :
    2 * (1 - cos (arccos (cos (x - y)) / 2)) ≤ (1 - cos x) + (1 - cos y) := by
  have hpair := vertex_cosine_pair x y (arccos (cos (x - y)))
    (arccos_nonneg _) (arccos_le_pi _) (cos_arccos (neg_one_le_cos _) (cos_le_one _)).symm
  linarith

/-- Half the signed integral of dx/y along an upper-half-plane geodesic starting at
direction t, where r is tanh of half its hyperbolic length. -/
noncomputable def halfTurn (r t : ℝ) : ℝ := arctan (r * cos t / (1 - r * sin t))

theorem halfTurn_sine {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (t : ℝ) :
    sin (halfTurn r t) = r * cos (t - halfTurn r t) := by
  let j := halfTurn r t
  have hp : 0 < 1 - r * sin t := by
    linarith [mul_le_mul_of_nonneg_left (sin_le_one t) hr]
  have hc : 0 < cos j := cos_arctan_pos _
  have htan : sin j / cos j = r * cos t / (1 - r * sin t) := by
    rw [← tan_eq_sin_div_cos]
    exact tan_arctan _
  have heq := (div_eq_div_iff hc.ne' hp.ne').mp htan
  change sin j = r * cos (t - j)
  rw [cos_sub]
  linarith only [heq]

/-- An exact identity for both endpoint deviations, with no endpoint normalization factors. -/
theorem two_tangent_identity {t j h r : ℝ}
    (hr : sin h = r) (hc : sin j = r * cos (t - j)) :
    r * ((1 - cos (t - h)) + (1 - cos (t - 2 * j + h))) =
      2 * cos j * sin (h - j) := by
  have hsum : sin h = sin j * cos (h - j) + cos j * sin (h - j) := by
    rw [← sin_add]
    congr 1
    ring
  calc
    _ = 2 * r - 2 * (r * cos (t - j)) * cos (h - j) := by
      rw [show t - h = (t - j) - (h - j) by ring,
        show t - 2 * j + h = (t - j) + (h - j) by ring, cos_sub, cos_add]
      ring
    _ = _ := by rw [← hc, ← hr]; linarith only [hsum]

/-- One explicit geodesic step, with j computed from the initial tangent and with terminal
tangent t−2j. The only assumptions are the range of the radius parameter. -/
theorem explicit_edge_loss {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (t : ℝ) :
    r * ((1 - cos (t - arcsin r)) + (1 - cos (t - 2 * halfTurn r t + arcsin r))) ≤
      2 * arcsin r - 2 * halfTurn r t := by
  let j := halfTurn r t
  let h := arcsin r
  have hj₀ : -(π / 2) ≤ j := (neg_pi_div_two_lt_arctan _).le
  have hj₁ : j ≤ π / 2 := (arctan_lt_pi_div_two _).le
  have hh : sin h = r := sin_arcsin (by linarith) hr'.le
  have hs : sin j = r * cos (t - j) := halfTurn_sine hr hr' t
  have hj : j ≤ h := by
    rw [← arcsin_sin hj₀ hj₁]
    apply arcsin_le_arcsin
    rw [hs]
    simpa using mul_le_mul_of_nonneg_left (cos_le_one (t-j)) hr
  have hsin : 0 ≤ sin (h - j) :=
    sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hj) (by linarith [arcsin_le_pi_div_two r])
  change r * ((1 - cos (t - h)) + (1 - cos (t - 2 * j + h))) ≤ 2 * h - 2 * j
  rw [two_tangent_identity hh hs]
  have hc := mul_le_mul_of_nonneg_right (cos_le_one j) hsin
  linarith [Real.sin_le (sub_nonneg.mpr hj)]

/-- Squared norm of the denominator of the Cayley transform of a radial geodesic. -/
noncomputable def edgeDen (t s : ℝ) : ℝ := (1 - s * sin t)^2 + (s * cos t)^2

theorem edgeDen_pos {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) (t : ℝ) : 0 < edgeDen t s := by
  have h : 0 < 1 - s * sin t := by linarith [mul_le_mul_of_nonneg_left (sin_le_one t) hs]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos h) (sq_nonneg _)

theorem halfTurn_derivative {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) (t : ℝ) :
    HasDerivAt (fun v => halfTurn v t) (cos t / edgeDen t s) s := by
  have hx : 0 < 1 - s * sin t := by
    linarith [mul_le_mul_of_nonneg_left (sin_le_one t) hs]
  have hp := ((hasDerivAt_id s).mul_const (cos t)).div
    ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).mul_const (sin t))) hx.ne'
  convert (Real.hasDerivAt_arctan _).comp s hp using 1
  all_goals first | rfl | (dsimp [edgeDen]; field_simp; ring)

/-- The integral of dx/y on the Cayley image of a radius equals twice the half turn. -/
theorem signed_edge_integral {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (t : ℝ) :
    (∫ s in (0 : ℝ)..r, 2 * cos t / edgeDen t s) = 2 * halfTurn r t := by
  have hder : ∀ s ∈ Set.uIcc 0 r, HasDerivAt (fun v => 2 * halfTurn v t)
      (2 * cos t / edgeDen t s) s := by
    intro s hs
    rw [Set.uIcc_of_le hr] at hs
    convert (halfTurn_derivative hs.1 (lt_of_le_of_lt hs.2 hr') t).const_mul 2 using 1
    all_goals first | rfl | ring
  have hcont : ContinuousOn (fun s => 2 * cos t / edgeDen t s) (Set.uIcc 0 r) := by
    apply continuousOn_const.div
    · unfold edgeDen
      fun_prop
    · intro s hs
      rw [Set.uIcc_of_le hr] at hs
      exact (edgeDen_pos hs.1 (lt_of_le_of_lt hs.2 hr') t).ne'
  simpa [halfTurn] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable)

#print axioms explicit_edge_loss
#print axioms vertex_loss
#print axioms signed_edge_integral

/-- Cartesian coordinates of the Cayley image of the radial segment
s exp(it), normalized to start at the upper-half-plane point i. -/
noncomputable def cayleyX (t s : ℝ) : ℝ := 2 * s * cos t / edgeDen t s
noncomputable def cayleyY (t s : ℝ) : ℝ := (1 - s ^ 2) / edgeDen t s

theorem edgeDen_expanded (t s : ℝ) : edgeDen t s = 1 - s * (2 * sin t) + s^2 := by
  unfold edgeDen
  linear_combination s^2 * sin_sq_add_cos_sq t

theorem cayleyX_derivative {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) (t : ℝ) :
    HasDerivAt (cayleyX t) (2 * cos t * (1 - s^2) / (edgeDen t s)^2) s := by
  have hn : HasDerivAt (fun v : ℝ => 2 * v * cos t) (2 * cos t) s := by
    simpa using ((hasDerivAt_id s).const_mul 2).mul_const (cos t)
  have hden : HasDerivAt (fun v : ℝ => 1 - v * (2 * sin t) + v^2)
      (-(2 * sin t) + 2*s) s := by
    convert ((hasDerivAt_const s (1:ℝ)).sub
      ((hasDerivAt_id s).mul_const (2 * sin t))).add ((hasDerivAt_id s).pow 2)
      using 1
    all_goals first | rfl | simp
  have hD : HasDerivAt (edgeDen t) (-(2 * sin t) + 2*s) s := by
    simpa only [show edgeDen t = (fun v : ℝ => 1 - v * (2 * sin t) + v^2)
      from funext (edgeDen_expanded t)] using hden
  convert hn.div hD (edgeDen_pos hs hs' t).ne' using 1
  all_goals first | rfl | (rw [edgeDen_expanded]; ring)

/-- The pullback of dx/y is computed from the derivatives of the actual Cartesian path. -/
theorem cayley_pullback {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) (t : ℝ) :
    deriv (cayleyX t) s / cayleyY t s = 2 * cos t / edgeDen t s := by
  rw [(cayleyX_derivative hs hs' t).deriv]
  have hd := (edgeDen_pos hs hs' t).ne'
  have hy : 1 - s ^ 2 ≠ 0 := by nlinarith [mul_pos (sub_pos.mpr hs') (show 0 < 1+s by linarith)]
  unfold cayleyY
  field_simp

theorem geodesic_integral_loss {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (t : ℝ) :
    r * ((1 - cos (t - arcsin r)) + (1 - cos (t - 2 * halfTurn r t + arcsin r))) ≤
      2 * arcsin r - ∫ s in (0:ℝ)..r, deriv (cayleyX t) s / cayleyY t s := by
  have he : (∫ s in (0:ℝ)..r, deriv (cayleyX t) s / cayleyY t s) =
      ∫ s in (0:ℝ)..r, 2 * cos t / edgeDen t s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hr] at hs
    exact cayley_pullback hs.1 (lt_of_le_of_lt hs.2 hr') t
  rw [he, signed_edge_integral hr hr' t]
  exact explicit_edge_loss hr hr' t

#print axioms geodesic_integral_loss

theorem terminal_tangent_coordinates {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (t : ℝ) :
    edgeDen t r * cos (t - 2 * halfTurn r t) = (1-r^2)*cos t ∧
    edgeDen t r * sin (t - 2 * halfTurn r t) = (1+r^2)*sin t-2*r := by
  let a := 1-r*sin t
  let b := r*cos t
  let j := halfTurn r t
  have ha : 0 < a := by dsimp [a]; linarith [mul_le_mul_of_nonneg_left (sin_le_one t) hr]
  have hc : 0 < cos j := cos_arctan_pos _
  have htan : sin j / cos j = b/a := by
    rw [← tan_eq_sin_div_cos]
    exact tan_arctan _
  have hratio := (div_eq_div_iff hc.ne' ha.ne').mp htan
  have hC : edgeDen t r * cos (2*j) = a^2-b^2 := by
    change (a^2+b^2)*cos (2*j) = _
    rw [cos_two_mul']
    linear_combination (a^2-b^2) * sin_sq_add_cos_sq j -
      2*(a*sin j+b*cos j)*hratio
  have hS : edgeDen t r * sin (2*j) = 2*a*b := by
    change (a^2+b^2)*sin (2*j) = _
    rw [sin_two_mul]
    linear_combination 2*(a*cos j-b*sin j)*hratio + 2*a*b*sin_sq_add_cos_sq j
  constructor
  · calc
      _ = cos t * (a^2-b^2) + sin t * (2*a*b) := by
        change edgeDen t r * cos (t-2*j) = _
        rw [cos_sub]
        linear_combination cos t * hC + sin t * hS
      _ = _ := by
        dsimp [a,b]
        linear_combination -r^2 * cos t * sin_sq_add_cos_sq t
  · calc
      _ = sin t * (a^2-b^2) - cos t * (2*a*b) := by
        change edgeDen t r * sin (t-2*j) = _
        rw [sin_sub]
        linear_combination sin t * hC - cos t * hS
      _ = _ := by
        dsimp [a,b]
        linear_combination (r^2*sin t-2*r) * sin_sq_add_cos_sq t

theorem cayleyY_derivative {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) (t : ℝ) :
    HasDerivAt (cayleyY t) (2*((1+s^2)*sin t-2*s)/(edgeDen t s)^2) s := by
  have hn : HasDerivAt (fun v : ℝ => 1-v^2) (-(2*s)) s := by
    convert (hasDerivAt_const s (1:ℝ)).sub ((hasDerivAt_id s).pow 2) using 1
    all_goals first | rfl | simp
  have hden : HasDerivAt (fun v : ℝ => 1 - v * (2 * sin t) + v^2)
      (-(2 * sin t) + 2*s) s := by
    convert ((hasDerivAt_const s (1:ℝ)).sub
      ((hasDerivAt_id s).mul_const (2 * sin t))).add ((hasDerivAt_id s).pow 2) using 1
    all_goals first | rfl | simp
  have hD : HasDerivAt (edgeDen t) (-(2 * sin t) + 2*s) s := by
    simpa only [show edgeDen t = (fun v : ℝ => 1 - v * (2 * sin t) + v^2)
      from funext (edgeDen_expanded t)] using hden
  convert hn.div hD (edgeDen_pos hs hs' t).ne' using 1
  all_goals first | rfl | (rw [edgeDen_expanded]; ring)

/-- The derivative of the actual Cayley geodesic has the direction t−2j. -/
theorem terminal_tangent {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (t : ℝ) :
    deriv (cayleyX t) r = (2 / edgeDen t r) * cos (t - 2 * halfTurn r t) ∧
    deriv (cayleyY t) r = (2 / edgeDen t r) * sin (t - 2 * halfTurn r t) := by
  obtain ⟨hc, hs⟩ := terminal_tangent_coordinates hr hr' t
  have hd := (edgeDen_pos hr hr' t).ne'
  rw [(cayleyX_derivative hr hr' t).deriv, (cayleyY_derivative hr hr' t).deriv]
  constructor <;> field_simp <;> nlinarith

#print axioms terminal_tangent

/-- Sum the angle deficits over adjacent pairs of edges and the signed integrals over
the edges. For a polygon, prev is the cyclic permutation giving the preceding edge. -/
theorem boundary_integral_loss {ι : Type*} [Fintype ι] (prev : Equiv.Perm ι)
    (t : ι → ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    let h := arcsin r
    let start := fun i => t i - h
    let finish := fun i => t i - 2 * halfTurn r (t i) + h
    (∑ i, 2 * r * (1 - cos (arccos (cos (start i - finish (prev i))) / 2))) +
      (∑ i, ∫ s in (0:ℝ)..r, deriv (cayleyX (t i)) s / cayleyY (t i) s) ≤
    (Fintype.card ι : ℝ) * (2*h) := by
  classical
  dsimp only
  let start := fun i => t i - arcsin r
  let finish := fun i => t i - 2 * halfTurn r (t i) + arcsin r
  let f := fun i => 1 - cos (start i)
  let g := fun i => 1 - cos (finish i)
  let v := fun i => 2*r*(1 - cos (arccos (cos (start i - finish (prev i))) / 2))
  let area := fun i => ∫ s in (0:ℝ)..r, deriv (cayleyX (t i)) s / cayleyY (t i) s
  have hv (i : ι) : v i ≤ r*(f i + g (prev i)) := by
    dsimp [v, f, g]
    linarith only [mul_le_mul_of_nonneg_left (vertex_loss (start i) (finish (prev i))) hr]
  have he (i : ι) : r * (f i + g i) + area i ≤ 2 * arcsin r := by
    exact (le_sub_iff_add_le).mp (geodesic_integral_loss hr hr' (t i))
  have ha : (∑ i, v i) ≤ ∑ i, r*(f i + g i) := by
    calc
      _ ≤ ∑ i, r*(f i + g (prev i)) := Finset.sum_le_sum fun i _ => hv i
      _ = _ := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Equiv.sum_comp prev g]
  change (∑ i, v i) + ∑ i, area i ≤ _
  calc
    _ ≤ (∑ i, r * (f i + g i)) + ∑ i, area i := by linarith
    _ = ∑ i, (r * (f i + g i) + area i) := Finset.sum_add_distrib.symm
    _ ≤ ∑ _i : ι, 2 * arcsin r := Finset.sum_le_sum fun i _ => he i
    _ = _ := by simp

#print axioms boundary_integral_loss

end HyperbolicPenny.BoundaryAngles
