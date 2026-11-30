import Mathlib

open Set
open scoped Pointwise
namespace PlanarTriangulations

noncomputable def tr (A : Set (ℝ × ℝ)) : ℝ :=
  2 * ((A ∩ interior (convexHull ℝ A)).ncard : ℝ)
    + ((A ∩ frontier (convexHull ℝ A)).ncard : ℝ) - 2


theorem triangulation_count (A : Set (ℝ × ℝ)) (ha : A.Finite) :
    tr A = A.ncard + ((A ∩ interior (convexHull ℝ A)).ncard : ℝ) - 2 := by
  have e : A ∩ frontier (convexHull ℝ A) = A \ interior (convexHull ℝ A) := by
    rw [frontier, (ha.isClosed_convexHull ℝ).closure_eq]
    ext x
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, subset_convexHull ℝ A h.1, h.2⟩⟩
  have h := Set.ncard_inter_add_ncard_sdiff_eq_ncard A (interior (convexHull ℝ A)) ha
  unfold tr
  rw [e]
  have hh : ((A ∩ interior (convexHull ℝ A)).ncard : ℝ) +
      ((A \ interior (convexHull ℝ A)).ncard : ℝ) = A.ncard := by exact_mod_cast h
  linarith

theorem triangulation_mono {A B : Set (ℝ × ℝ)} (hab : A ⊆ B) (hb : B.Finite) :
    tr A ≤ tr B := by
  rw [triangulation_count A (hb.subset hab), triangulation_count B hb]
  have hi : A ∩ interior (convexHull ℝ A) ⊆ B ∩ interior (convexHull ℝ B) :=
    inter_subset_inter hab (interior_mono (convexHull_mono hab))
  have h₁ : (A.ncard : ℝ) ≤ B.ncard := by exact_mod_cast Set.ncard_le_ncard hab hb
  have h₂ : ((A ∩ interior (convexHull ℝ A)).ncard : ℝ) ≤
      (B ∩ interior (convexHull ℝ B)).ncard := by
    exact_mod_cast Set.ncard_le_ncard hi (hb.inter_of_left _)
  linarith

theorem axis_count (X : Set ℝ) (hx : X.Finite) (hcard : 2 ≤ X.ncard) :
    (X ∩ interior (convexHull ℝ X)).ncard + 2 = X.ncard := by
  classical
  let s := hx.toFinset
  have hc : 2 ≤ s.card := by simpa only [s, ← Set.ncard_eq_toFinset_card X hx] using hcard
  have hn : s.Nonempty := Finset.card_pos.mp (by omega)
  let l := s.min' hn
  let u := s.max' hn
  have hl : l ∈ X := hx.mem_toFinset.mp (s.min'_mem hn)
  have hu : u ∈ X := hx.mem_toFinset.mp (s.max'_mem hn)
  have cover : X ⊆ Icc l u := fun x h => ⟨s.min'_le _ (hx.mem_toFinset.mpr h), s.le_max' _ (hx.mem_toFinset.mpr h)⟩
  have hlu : l < u := by
    by_contra! h
    have hs : X ⊆ {l} := fun x h' => by simpa using le_antisymm ((cover h').2.trans h) (cover h').1
    have := Set.ncard_le_ncard hs (Set.finite_singleton l)
    simp at this
    omega
  have hull : convexHull ℝ X = Icc l u := by
    refine (convexHull_min cover (convex_Icc _ _)).antisymm ?_
    exact (convex_convexHull ℝ X).ordConnected.out (subset_convexHull ℝ X hl) (subset_convexHull ℝ X hu)
  rw [hull, interior_Icc]
  have hd : X \ Ioo l u = {l,u} := by
    ext x
    constructor
    · intro ⟨hx',h⟩
      have := cover hx'
      simp only [mem_Ioo, not_and_or, not_lt] at h
      rcases h with h | h
      · exact Or.inl (le_antisymm h this.1)
      · exact Or.inr (le_antisymm this.2 h)
    · rintro (rfl|rfl)
      · exact ⟨hl, fun hp => lt_irrefl _ hp.1⟩
      · exact ⟨hu, fun hp => lt_irrefl _ hp.2⟩
  have h := Set.ncard_inter_add_ncard_sdiff_eq_ncard X (Ioo l u) hx
  simpa [hd,hlu.ne] using h

theorem grid_count (X Y : Set ℝ) (hx : X.Finite) (hy : Y.Finite)
    (hX : 2 ≤ X.ncard) (hY : 2 ≤ Y.ncard) :
    tr (X ×ˢ Y) = 2 * ((X.ncard : ℝ) - 1) * ((Y.ncard : ℝ) - 1) := by
  have Xc := axis_count X hx hX
  have Yc := axis_count Y hy hY
  rw [triangulation_count _ (hx.prod hy), convexHull_prod, interior_prod_eq,
    Set.prod_inter_prod, Set.ncard_prod, Set.ncard_prod]
  push_cast
  have Xr : ((X ∩ interior (convexHull ℝ X)).ncard : ℝ) + 2 = X.ncard := by exact_mod_cast Xc
  have Yr : ((Y ∩ interior (convexHull ℝ Y)).ncard : ℝ) + 2 = Y.ncard := by exact_mod_cast Yc
  rw [← Xr, ← Yr]
  ring

open scoped Pointwise

theorem line_sum (X U : Set ℝ) (hx : X.Finite) (hu : U.Finite)
    (hc : 2 ≤ X.ncard) (hd : 2 ≤ U.ncard) :
    (X.ncard : ℝ) + U.ncard - 1 ≤ (X + U).ncard := by
  classical
  let s := hx.toFinset
  let t := hu.toFinset
  have sc : s.card = X.ncard := (Set.ncard_eq_toFinset_card X hx).symm
  have tc : t.card = U.ncard := (Set.ncard_eq_toFinset_card U hu).symm
  have hn : s.Nonempty := Finset.card_pos.mp (by omega)
  have hm : t.Nonempty := Finset.card_pos.mp (by omega)
  have e : ((s + t : Finset ℝ) : Set ℝ) = X + U := by simp [s,t]
  have h := cauchy_davenport_add_of_linearOrder_isCancelAdd hn hm
  have hst : (s + t).card = (X + U).ncard := by rw [← e, Set.ncard_coe_finset]
  have hh : X.ncard + U.ncard ≤ (X + U).ncard + 1 := by omega
  exact sub_le_iff_le_add.mpr (by exact_mod_cast hh)

theorem grid_arithmetic {a b p q t c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (hsize : t ≤ 2*a*b)
    (hgrowth : t + 2*p*b + 2*q*a + 2*p*q ≤ c) :
    Real.sqrt t + Real.sqrt (2*p*q) ≤ Real.sqrt c := by
  have hn : 0 ≤ 2*p*q := by positivity
  have hm : t * (2*p*q) ≤ (p*b + q*a)^2 := by
    have h := mul_le_mul_of_nonneg_right hsize hn
    nlinarith [sq_nonneg (p*b - q*a)]
  have hcross : Real.sqrt t * Real.sqrt (2*p*q) ≤ p*b+q*a := by
    rw [← Real.sqrt_mul ht, ← Real.sqrt_sq (show 0 ≤ p*b+q*a by positivity)]
    exact Real.sqrt_le_sqrt hm
  apply Real.le_sqrt_of_sq_le
  nlinarith [Real.sq_sqrt ht, Real.sq_sqrt hn]

theorem coordinate_counts {A : Set (ℝ × ℝ)} (hf : A.Finite) (hn : ¬ Collinear ℝ A) :
    2 ≤ (Prod.fst '' A).ncard ∧ 2 ≤ (Prod.snd '' A).ncard := by
  constructor
  · by_contra! h
    obtain ⟨x,hx⟩ := (Set.ncard_le_one_iff_subset_singleton (hf.image Prod.fst)).mp (by omega)
    apply hn
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨(x,0), (0,1), ?_⟩
    intro a ha
    have he : a.1 = x := hx (mem_image_of_mem _ ha)
    exact ⟨a.2, by ext <;> simp [he]⟩
  · by_contra! h
    obtain ⟨y,hy⟩ := (Set.ncard_le_one_iff_subset_singleton (hf.image Prod.snd)).mp (by omega)
    apply hn
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨(0,y), (1,0), ?_⟩
    intro a ha
    have he : a.2 = y := hy (mem_image_of_mem _ ha)
    exact ⟨a.1, by ext <;> simp [he]⟩

theorem projection_bound {A : Set (ℝ × ℝ)} (hf : A.Finite) (hn : ¬ Collinear ℝ A) :
    tr A ≤ 2 * (((Prod.fst '' A).ncard:ℝ)-1) * (((Prod.snd '' A).ncard:ℝ)-1) := by
  obtain ⟨hx,hy⟩ := coordinate_counts hf hn
  rw [← grid_count _ _ (hf.image Prod.fst) (hf.image Prod.snd) hx hy]
  exact triangulation_mono (fun a ha => ⟨⟨a,ha,rfl⟩,⟨a,ha,rfl⟩⟩)
    ((hf.image Prod.fst).prod (hf.image Prod.snd))

theorem sum_noncollinear {A B : Set (ℝ × ℝ)} (hn : ¬ Collinear ℝ A) (hb : B.Nonempty) :
    ¬ Collinear ℝ (A+B) := by
  obtain ⟨b,hb⟩ := hb
  intro hs
  obtain ⟨o,v,hs⟩ := (collinear_iff_exists_forall_eq_smul_vadd (A+B)).mp hs
  apply hn
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨o-b,v,?_⟩
  intro a ha
  obtain ⟨r,hr⟩ := hs (a+b) (Set.add_mem_add ha hb)
  refine ⟨r,?_⟩
  change a+b = r • v + o at hr
  change a = r • v + (o-b)
  rw [← add_sub_assoc, ← hr, add_sub_cancel_right]

private theorem hull_interior_nonempty {A : Set (ℝ × ℝ)} (hn : ¬ Collinear ℝ A) :
    (interior (convexHull ℝ A)).Nonempty := by
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
  apply (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial ℝ (ℝ × ℝ) (ℝ × ℝ)).mpr
  apply Submodule.eq_top_of_finrank_eq
  have hle := Submodule.finrank_le (vectorSpan ℝ A)
  rw [collinear_iff_finrank_le_one] at hn
  simpa only [Module.finrank_prod, Module.finrank_self] using
    (show Module.finrank ℝ (vectorSpan ℝ A) = Module.finrank ℝ (ℝ × ℝ) from by
      rw [Module.finrank_prod, Module.finrank_self] at hle ⊢
      omega)

theorem interior_point_at_height {A : Set (ℝ × ℝ)} (hn : ¬ Collinear ℝ A) {lo hi : (ℝ × ℝ)}
    (hl : lo ∈ A) (hh : hi ∈ A) {y : ℝ} (hly : lo.2 < y) (hyh : y < hi.2) :
    ∃ x : ℝ, (x,y) ∈ interior (convexHull ℝ A) := by
  obtain ⟨z,hz⟩ := hull_interior_nonempty hn
  have choosePoint (p : (ℝ × ℝ)) (hp : p ∈ A) (hy : y ∈ openSegment ℝ z.2 p.2) :
      ∃ x : ℝ, (x,y) ∈ interior (convexHull ℝ A) := by
    let f := (LinearMap.snd ℝ ℝ ℝ).toAffineMap
    change y ∈ openSegment ℝ (f z) (f p) at hy
    rw [← image_openSegment] at hy
    obtain ⟨⟨x,t⟩,ht,e⟩ := hy
    change t = y at e
    subst t
    exact ⟨x,(convex_convexHull ℝ A).openSegment_interior_self_subset_interior hz
      (subset_convexHull ℝ A hp) ht⟩
  rcases lt_trichotomy z.2 y with h | h | h
  · exact choosePoint hi hh (Ioo_subset_openSegment ⟨h,hyh⟩)
  · exact ⟨z.1, by simpa only [← h, Prod.mk.eta] using hz⟩
  · apply choosePoint lo hl
    rw [openSegment_symm]
    exact Ioo_subset_openSegment ⟨hly,h⟩


private theorem row_finite {A : Set (ℝ × ℝ)} (hA : A.Finite) (y : ℝ) : (({x : ℝ | (x,y) ∈ A})).Finite :=
  hA.preimage (Function.Injective.injOn (fun _ _ h => congrArg Prod.fst h :
    Function.Injective (fun x : ℝ => (x,y))))

private theorem shifted_interior {A : Set (ℝ × ℝ)} {U : Set ℝ} {x y u : ℝ}
    (hx : (x,y) ∈ interior (convexHull ℝ A)) (hu : u ∈ U) :
    (x+u,y) ∈ interior (convexHull ℝ ((A + (U ×ˢ ({0}:Set ℝ))))) := by
  rw [convexHull_add]
  apply subset_interior_add_left
  exact ⟨(x,y),hx,(u,0),subset_convexHull ℝ _ ⟨hu,rfl⟩,by simp⟩

private theorem horizontal_between {a x b y : ℝ} (h : x ∈ openSegment ℝ a b) :
    (x,y) ∈ openSegment ℝ (a,y) (b,y) := by
  rcases h with ⟨s,t,hs,ht,hst,he⟩
  refine ⟨s,t,hs,ht,hst,Prod.ext he ?_⟩
  change s*y+t*y=y
  rw [← add_mul,hst,one_mul]

private theorem add_mem_expand {A : Set (ℝ × ℝ)} {U : Set ℝ} {x y u : ℝ}
    (hx : (x,y) ∈ A) (hu : u ∈ U) : (x+u,y) ∈ (A + (U ×ˢ ({0}:Set ℝ))) :=
  ⟨(x,y),hx,(u,0),⟨hu,rfl⟩,by simp⟩

private theorem add_all_but_endpoint {A : Set (ℝ × ℝ)} {U : Set ℝ}
    {x z y l h : ℝ} (hx : (x,y) ∈ A) (hz : (z,y) ∈ interior (convexHull ℝ A))
    (hl : l ∈ U) (hh : h ∈ U) (bounds : U ⊆ Icc l h) :
    ∃ e ∈ U, (fun u => x+u) '' (U \ {e}) ⊆ ({x : ℝ | (x,y) ∈ ((((A + (U ×ˢ ({0}:Set ℝ)))) ∩ interior (convexHull ℝ ((A + (U ×ˢ ({0}:Set ℝ)))))))}) := by
  rcases lt_trichotomy x z with hxz | hxz | hxz
  · refine ⟨l,hl,?_⟩
    rintro _ ⟨u,⟨hu,hne⟩,rfl⟩
    change u ≠ l at hne
    refine ⟨add_mem_expand hx hu,?_⟩
    have hint := shifted_interior hz hh
    apply (convex_convexHull ℝ ((A + (U ×ˢ ({0}:Set ℝ))))).openSegment_self_interior_subset_interior
      (subset_convexHull ℝ _ (add_mem_expand hx hl)) hint
    apply horizontal_between
    apply Ioo_subset_openSegment
    exact ⟨add_lt_add_right (lt_of_le_of_ne (bounds hu).1 hne.symm) x,
      add_lt_add_of_lt_of_le hxz (bounds hu).2⟩
  · subst z
    refine ⟨l,hl,?_⟩
    rintro _ ⟨u,⟨hu,_⟩,rfl⟩
    exact ⟨add_mem_expand hx hu,shifted_interior hz hu⟩
  · refine ⟨h,hh,?_⟩
    rintro _ ⟨u,⟨hu,hne⟩,rfl⟩
    change u ≠ h at hne
    refine ⟨add_mem_expand hx hu,?_⟩
    have hint := shifted_interior hz hl
    apply (convex_convexHull ℝ ((A + (U ×ˢ ({0}:Set ℝ))))).openSegment_interior_self_subset_interior
      hint (subset_convexHull ℝ _ (add_mem_expand hx hh))
    apply horizontal_between
    apply Ioo_subset_openSegment
    exact ⟨add_lt_add_of_lt_of_le hxz (bounds hu).1,add_lt_add_right
      (lt_of_le_of_ne (bounds hu).2 hne) x⟩


private theorem card_sum_row {E U : Set ℝ} (hf : E.Finite) (hg : U.Finite)
    (he : E.Nonempty) (hu : U.Nonempty) :
    E.ncard + (U.ncard - 1) ≤ (E+U).ncard := by
  classical
  let s := hf.toFinset
  let t := hg.toFinset
  have hs : s.Nonempty := by simpa [s] using he
  have ht : t.Nonempty := by simpa [t] using hu
  have H := cauchy_davenport_add_of_linearOrder_isCancelAdd hs ht
  have hst : (s+t).card = (E+U).ncard := by
    have e : ((s+t : Finset ℝ) : Set ℝ) = E+U := by simp [s,t]
    rw [← e, Set.ncard_coe_finset]
  have h1 : s.card = E.ncard := (Set.ncard_eq_toFinset_card E hf).symm
  have h2 : t.card = U.ncard := (Set.ncard_eq_toFinset_card U hg).symm
  have hp := Finset.card_pos.mpr ht
  omega

private theorem points_straddle {A : Set (ℝ × ℝ)} {y : ℝ}
    (hy : y ∈ interior (convexHull ℝ (Prod.snd '' A))) :
    (∃ p ∈ A, p.2 < y) ∧ (∃ p ∈ A, y < p.2) := by
  constructor
  · by_contra! h
    have sub : Prod.snd '' A ⊆ Ici y := by
      rintro _ ⟨a,ha,rfl⟩
      exact h a ha
    have hi := interior_mono (convexHull_min sub (convex_Ici y)) hy
    simp at hi
  · by_contra! h
    have sub : Prod.snd '' A ⊆ Iic y := by
      rintro _ ⟨a,ha,rfl⟩
      exact h a ha
    have hi := interior_mono (convexHull_min sub (convex_Iic y)) hy
    simp at hi

theorem horizontal_interior_row_growth
    {A : Set (ℝ × ℝ)} {U : Set ℝ} (hA : A.Finite) (hU : U.Finite)
    (hn : ¬ Collinear ℝ A) (hcard : 2 ≤ U.ncard) {y : ℝ}
    (hy : y ∈ Prod.snd '' A ∩ interior (convexHull ℝ (Prod.snd '' A))) :
    ({x : ℝ | (x,y) ∈ A ∩ interior (convexHull ℝ A)}).ncard + (U.ncard - 1) ≤
      ({x : ℝ | (x,y) ∈ (A + U ×ˢ ({0} : Set ℝ)) ∩
        interior (convexHull ℝ (A + U ×ˢ ({0} : Set ℝ)))}).ncard := by
  classical
  have hu : U.Nonempty := (Set.ncard_pos hU).mp (by omega)
  have ht := row_finite ((hA.add (hU.prod (Set.finite_singleton 0))).inter_of_left
      (interior (convexHull ℝ ((A + (U ×ˢ ({0}:Set ℝ))))))) y
  change (({x : ℝ | (x,y) ∈ ((((A + (U ×ˢ ({0}:Set ℝ)))) ∩ interior (convexHull ℝ ((A + (U ×ˢ ({0}:Set ℝ)))))))})).Finite at ht
  rcases (({x : ℝ | (x,y) ∈ ((A ∩ interior (convexHull ℝ A)))})).eq_empty_or_nonempty with hem | he
  · rw [hem]
    simp only [Set.ncard_empty,zero_add]
    obtain ⟨⟨x,t⟩,hx,ety⟩ := hy.1
    change t = y at ety
    subst t
    obtain ⟨⟨lo,hlo,hloy⟩,⟨hi,hhi,hyhi⟩⟩ := points_straddle hy.2
    obtain ⟨z,hz⟩ := interior_point_at_height hn hlo hhi hloy hyhi
    let s := hU.toFinset
    have hs : s.Nonempty := by simpa [s] using hu
    let l := s.min' hs
    let h := s.max' hs
    have hl : l ∈ U := hU.mem_toFinset.mp (s.min'_mem hs)
    have hh : h ∈ U := hU.mem_toFinset.mp (s.max'_mem hs)
    have bounds : U ⊆ Icc l h := fun _ hv =>
      ⟨s.min'_le _ (hU.mem_toFinset.mpr hv),s.le_max' _ (hU.mem_toFinset.mpr hv)⟩
    obtain ⟨e,he,hte⟩ := add_all_but_endpoint hx hz hl hh bounds
    have hle := Set.ncard_le_ncard hte ht
    rw [Set.ncard_image_of_injective _ (fun _ _ hz => add_left_cancel hz),
      Set.ncard_sdiff_singleton_of_mem he] at hle
    exact hle
  · have hs : ({x : ℝ | (x,y) ∈ ((A ∩ interior (convexHull ℝ A)))}) + U ⊆ ({x : ℝ | (x,y) ∈ ((((A + (U ×ˢ ({0}:Set ℝ)))) ∩ interior (convexHull ℝ ((A + (U ×ˢ ({0}:Set ℝ)))))))}) := by
      rintro _ ⟨x,⟨hx,hi⟩,u,hu',rfl⟩
      exact ⟨add_mem_expand hx hu',shifted_interior hi hu'⟩
    exact (card_sum_row (row_finite (hA.inter_of_left _) y) hU he hu).trans
      (Set.ncard_le_ncard hs ht)

theorem num_rows (S : Set (ℝ × ℝ)) (Y : Set ℝ) (hs : S.Finite) (hy : Y.Finite)
    (hcover : Prod.snd '' S ⊆ Y) :
    S.ncard = ∑ y ∈ hy.toFinset, {x : ℝ | (x,y) ∈ S}.ncard := by
  classical
  have hm : ∀ a ∈ hs.toFinset, a.2 ∈ hy.toFinset := fun a h => hy.mem_toFinset.mpr
    (hcover ⟨a,hs.mem_toFinset.mp h,rfl⟩)
  rw [Set.ncard_eq_toFinset_card S hs, Finset.card_eq_sum_card_fiberwise (f := Prod.snd) hm]
  apply Finset.sum_congr rfl
  intro y _
  let f := hs.toFinset.filter (fun a => a.2 = y)
  change f.card = _
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun a _ => a.1)
  · intro ⟨x,v⟩ h
    have h' : (x,v) ∈ S ∧ v = y := by simpa [f] using h
    simpa [← h'.2] using h'.1
  · intro ⟨x,v⟩ ⟨z,w⟩ hb hc he
    have h₁ : v = y := (Finset.mem_filter.mp hb).2
    have h₂ : w = y := (Finset.mem_filter.mp hc).2
    exact Prod.ext he (h₁.trans h₂.symm)
  · intro x hx
    exact ⟨(x,y), by simpa [f] using hx, rfl⟩

theorem row_sum_gain (A : Set (ℝ × ℝ)) (U : Set ℝ) (y : ℝ)
    (ha : A.Finite) (hu : U.Finite) (hne : y ∈ Prod.snd '' A) (hU : 2 ≤ U.ncard) :
    {x : ℝ | (x,y) ∈ A}.ncard + (U.ncard-1) ≤
      {x : ℝ | (x,y) ∈ A + (U ×ˢ ({0}:Set ℝ))}.ncard := by
  classical
  let X : Set ℝ := {x | (x,y) ∈ A}
  have hX : X.Finite := (ha.image Prod.fst).subset (fun x hx => ⟨(x,y),hx,rfl⟩)
  obtain ⟨a,ha',rfl⟩ := hne
  have hxn : X.Nonempty := ⟨a.1,by simpa [X] using ha'⟩
  have hu' : U.Nonempty := (Set.ncard_pos hu).mp (by omega)
  have e : {x : ℝ | (x,a.2) ∈ A + (U ×ˢ ({0}:Set ℝ))} = X+U := by
    ext x
    constructor
    · rintro ⟨⟨s,t⟩,hs,⟨u,v⟩,⟨hu,hv⟩,he⟩
      have h : v=0 := hv
      have xeq := congrArg Prod.fst he
      have yeq := congrArg Prod.snd he
      simp [h] at xeq yeq
      exact ⟨s,by simpa [X,← yeq] using hs,u,hu,xeq⟩
    · rintro ⟨s,hs,u,hu,rfl⟩
      exact ⟨(s,a.2),hs,(u,0),⟨hu,rfl⟩,by simp⟩
  rw [e]
  have hn := cauchy_davenport_add_of_linearOrder_isCancelAdd
    (hX.toFinset_nonempty.mpr hxn) (hu.toFinset_nonempty.mpr hu')
  have ec : ((hX.toFinset + hu.toFinset : Finset ℝ) : Set ℝ) = X+U := by simp
  have hc : (hX.toFinset+hu.toFinset).card = (X+U).ncard := by rw [← ec, Set.ncard_coe_finset]
  rw [← Set.ncard_eq_toFinset_card X hX, ← Set.ncard_eq_toFinset_card U hu, hc] at hn
  change X.ncard + (U.ncard-1) ≤ _
  omega

theorem total_gain (S T : Set (ℝ×ℝ)) (Y : Set ℝ) (hs : S.Finite) (ht : T.Finite)
    (hy : Y.Finite) (hS : Prod.snd '' S ⊆ Y) (hT : Prod.snd '' T ⊆ Y) (n : ℕ)
    (hrow : ∀ y ∈ Y, {x : ℝ | (x,y) ∈ S}.ncard + n ≤ {x : ℝ | (x,y) ∈ T}.ncard) :
    S.ncard + Y.ncard*n ≤ T.ncard := by
  classical
  rw [num_rows S Y hs hy hS, num_rows T Y ht hy hT]
  have h := Finset.sum_le_sum (s := hy.toFinset) (fun y h => hrow y (hy.mem_toFinset.mp h))
  simpa [Finset.sum_add_distrib, ← Set.ncard_eq_toFinset_card Y hy] using h

theorem height_interior (S : Set (ℝ × ℝ)) : Prod.snd '' (S ∩ interior (convexHull ℝ S)) ⊆
    (Prod.snd '' S) ∩ interior (convexHull ℝ (Prod.snd '' S)) := by
  rintro _ ⟨a,⟨ha,hi⟩,rfl⟩
  refine ⟨⟨a,ha,rfl⟩,?_⟩
  have h := isOpenMap_snd.image_interior_subset (convexHull ℝ S) ⟨a,hi,rfl⟩
  have e : Prod.snd '' convexHull ℝ S = convexHull ℝ (Prod.snd '' S) :=
    (LinearMap.snd ℝ ℝ ℝ).image_convexHull S
  rwa [e] at h

theorem horizontal_from_rows {A : Set (ℝ×ℝ)} {U : Set ℝ} (hf : A.Finite) (hu : U.Finite)
    (hw : 2 ≤ (Prod.snd '' A).ncard) (hc : 2 ≤ U.ncard)
    (hr : ∀ y ∈ (Prod.snd '' A) ∩ interior (convexHull ℝ (Prod.snd '' A)),
      {x : ℝ | (x,y) ∈ A ∩ interior (convexHull ℝ A)}.ncard + (U.ncard-1) ≤
      {x : ℝ | (x,y) ∈ (A + U ×ˢ ({0} : Set ℝ)) ∩
        interior (convexHull ℝ (A + U ×ˢ ({0}:Set ℝ)))}.ncard) :
    tr A + 2 * ((U.ncard:ℝ)-1) * (((Prod.snd '' A).ncard:ℝ)-1) ≤
       tr (A + (U ×ˢ ({0} : Set ℝ))) := by
  let K := A + (U ×ˢ ({0}:Set ℝ))
  let Y := Prod.snd '' A
  let Z := Y ∩ interior (convexHull ℝ Y)
  have hk : K.Finite := hf.add (hu.prod (Set.finite_singleton 0))
  have hy : Y.Finite := hf.image _
  have hz : Z.Finite := hy.inter_of_left _
  have e : Prod.snd '' K = Y := by
    obtain ⟨u,h⟩ := (Set.ncard_pos hu).mp (show 0 < U.ncard by omega)
    ext y
    constructor
    · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
      have hb' : b.2 = 0 := hb.2
      exact ⟨a,ha,by simp [hb']⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a+(u,0),⟨a,ha,(u,0),⟨h,rfl⟩,rfl⟩,by simp⟩
  have htotal := total_gain A K Y hf hk hy Subset.rfl e.subset (U.ncard-1)
    (fun y h => row_sum_gain A U y hf hu h hc)
  have kc := height_interior K
  rw [e] at kc
  have hinner := total_gain _ _ Z (hf.inter_of_left _) (hk.inter_of_left _) hz
    (height_interior A) kc (U.ncard-1) hr
  have hsize : Z.ncard + 2 = Y.ncard := axis_count Y hy hw
  change tr A + 2 * ((U.ncard:ℝ)-1) * ((Y.ncard:ℝ)-1) ≤ tr K
  rw [triangulation_count A hf, triangulation_count K hk]
  have h₁ : (A.ncard:ℝ) + Y.ncard * ((U.ncard:ℝ)-1) ≤ K.ncard := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show 1 ≤ U.ncard by omega),
      Nat.cast_one] using (show ((A.ncard + Y.ncard*(U.ncard-1):ℕ):ℝ) ≤ (K.ncard:ℝ) by exact_mod_cast htotal)
  have h₂ : ((A ∩ interior (convexHull ℝ A)).ncard:ℝ) + Z.ncard * ((U.ncard:ℝ)-1)
      ≤ (K ∩ interior (convexHull ℝ K)).ncard := by
    have h' : (((A ∩ interior (convexHull ℝ A)).ncard + Z.ncard*(U.ncard-1):ℕ):ℝ) ≤
      ((K ∩ interior (convexHull ℝ K)).ncard:ℝ) := by exact_mod_cast hinner
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show 1 ≤ U.ncard by omega),Nat.cast_one] using h'
  have hs : (Z.ncard:ℝ) + 2 = Y.ncard := by exact_mod_cast hsize
  rw [← hs] at h₁ ⊢
  nlinarith

theorem tr_swap (A : Set (ℝ × ℝ)) (hf : A.Finite) : tr (Prod.swap '' A) = tr A := by
  have h : Prod.swap '' convexHull ℝ A = convexHull ℝ (Prod.swap '' A) :=
    (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap.image_convexHull A
  have hi : Prod.swap '' interior (convexHull ℝ A) = interior (Prod.swap '' convexHull ℝ A) :=
    (Homeomorph.prodComm ℝ ℝ).image_interior _
  have he : (Prod.swap '' A) ∩ interior (convexHull ℝ (Prod.swap '' A)) =
      Prod.swap '' (A ∩ interior (convexHull ℝ A)) := by
    rw [← h, ← hi, Set.image_inter Prod.swap_injective]
  rw [triangulation_count _ (hf.image _), triangulation_count A hf, he,
    Set.ncard_image_of_injective _ Prod.swap_injective, Set.ncard_image_of_injective _ Prod.swap_injective]

theorem noncol_swap {A : Set (ℝ×ℝ)} (hn : ¬ Collinear ℝ A) : ¬ Collinear ℝ (Prod.swap '' A) := by
  intro hc
  obtain ⟨o,v,hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hc
  apply hn
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨o.swap,v.swap,?_⟩
  intro a ha
  obtain ⟨r,hr⟩ := hv a.swap ⟨a,ha,rfl⟩
  exact ⟨r,by simpa using congrArg Prod.swap hr⟩

theorem swap_added (A : Set (ℝ×ℝ)) (U : Set ℝ) :
    Prod.swap '' (A + (({0}:Set ℝ) ×ˢ U)) = (Prod.swap '' A) + U ×ˢ ({0}:Set ℝ) := by
  have h : Prod.swap '' (A + (({0}:Set ℝ) ×ˢ U)) = (Prod.swap '' A) + Prod.swap '' (({0}:Set ℝ) ×ˢ U) := by
    ext z
    constructor
    · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
      exact ⟨a.swap,⟨a,ha,rfl⟩,b.swap,⟨b,hb,rfl⟩,rfl⟩
    · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
      exact ⟨a+b,⟨a,ha,b,hb,rfl⟩,rfl⟩
  rwa [Set.image_swap_prod] at h

theorem axis_growth (A : Set (ℝ×ℝ)) (U : Set ℝ) (hf : A.Finite) (hu : U.Finite)
    (hn : ¬ Collinear ℝ A) (hc : 2 ≤ U.ncard) :
    (tr A + 2 * ((U.ncard:ℝ)-1) * (((Prod.snd '' A).ncard:ℝ)-1)
       ≤ tr (A + (U ×ˢ ({0} : Set ℝ)))) ∧
    (tr A + 2 * ((U.ncard:ℝ)-1) * (((Prod.fst '' A).ncard:ℝ)-1)
       ≤ tr (A + (({0} : Set ℝ) ×ˢ U))) := by
  have gain {S : Set (ℝ×ℝ)} (hs : S.Finite) (hh : ¬ Collinear ℝ S) :=
    horizontal_from_rows hs hu (coordinate_counts hs hh).2 hc
      (fun y hy => horizontal_interior_row_growth hs hu hh hc hy)
  refine ⟨gain hf hn,?_⟩
  have h := gain (hf.image Prod.swap) (noncol_swap hn)
  have e : Prod.snd '' (Prod.swap '' A) = Prod.fst '' A := by rw [Set.image_image]; rfl
  rw [e, ← swap_added, tr_swap A hf, tr_swap _ (hf.add ((Set.finite_singleton 0).prod hu))] at h
  exact h

/-- Each new axis level contributes according to the number of occupied transverse lines. -/
theorem grid_growth {A : Set (ℝ × ℝ)} (hf : A.Finite) (hn : ¬ Collinear ℝ A)
    {U V : Set ℝ} (hu : U.Finite) (hv : V.Finite) (hU : 2 ≤ U.ncard) (hV : 2 ≤ V.ncard) :
    tr A + 2 * ((U.ncard:ℝ)-1) * (((Prod.snd '' A).ncard:ℝ)-1)
      + 2 * ((V.ncard:ℝ)-1) * (((Prod.fst '' A).ncard:ℝ)-1)
      + 2 * ((U.ncard:ℝ)-1) * ((V.ncard:ℝ)-1) ≤ tr (A + (U ×ˢ V)) := by
  have hw := (coordinate_counts hf hn).1
  have q : (2:ℝ) ≤ V.ncard := by exact_mod_cast hV
  let K := A + (U ×ˢ ({0} : Set ℝ))
  have kf : K.Finite := hf.add (hu.prod (Set.finite_singleton _))
  have ku : U.Nonempty := (Set.ncard_pos hu).mp (by omega)
  have kn : ¬ Collinear ℝ K := sum_noncollinear hn (ku.prod (Set.singleton_nonempty 0))
  have e : Prod.fst '' K = (Prod.fst '' A) + U := by
    ext x
    constructor
    · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
      exact ⟨a.1,⟨a,ha,rfl⟩,b.1,hb.1,rfl⟩
    · rintro ⟨_,⟨a,ha,rfl⟩,u,hu,rfl⟩
      exact ⟨a+(u,0),⟨a,ha,(u,0),⟨hu,rfl⟩,rfl⟩,rfl⟩
  have grow := line_sum (Prod.fst '' A) U (hf.image _) hu hw hU
  rw [← e] at grow
  have kg := (axis_growth A U hf hu hn hU).1
  have vg := (axis_growth K V kf hv kn hV).2
  change _ ≤ tr K at kg
  have eqSum : K + (({0}:Set ℝ) ×ˢ V) = A + (U ×ˢ V) := by
    simp only [K, add_assoc, Set.prod_add_prod_comm, Set.singleton_zero, add_zero, zero_add]
  rw [eqSum] at vg
  nlinarith [mul_nonneg (sub_nonneg.mpr grow) (show 0 ≤ (V.ncard:ℝ)-1 by linarith)]

theorem one_grid {A : Set (ℝ × ℝ)} (hf : A.Finite) (hn : ¬ Collinear ℝ A)
    {U V : Set ℝ} (hu : U.Finite) (hv : V.Finite) (hU : 2 ≤ U.ncard) (hV : 2 ≤ V.ncard) :
    Real.sqrt (tr A) + Real.sqrt (tr (U ×ˢ V)) ≤ Real.sqrt (tr (A + (U ×ˢ V))) := by
  obtain ⟨hw,hh⟩ := coordinate_counts hf hn
  have w : (2:ℝ) ≤ (Prod.fst '' A).ncard := by exact_mod_cast hw
  have h : (2:ℝ) ≤ (Prod.snd '' A).ncard := by exact_mod_cast hh
  have p : (2:ℝ) ≤ U.ncard := by exact_mod_cast hU
  have q : (2:ℝ) ≤ V.ncard := by exact_mod_cast hV
  have ac : (2:ℝ) ≤ A.ncard := by
    exact_mod_cast hw.trans (Set.ncard_image_le hf)
  have ht : 0 ≤ tr A := by
    rw [triangulation_count A hf]
    linarith [show (0:ℝ) ≤ (A ∩ interior (convexHull ℝ A)).ncard by positivity]
  rw [grid_count U V hu hv hU hV]
  apply grid_arithmetic (a := ((Prod.fst '' A).ncard:ℝ)-1) (b := ((Prod.snd '' A).ncard:ℝ)-1)
    (by linarith) (by linarith) (by linarith) (by linarith) ht (projection_bound hf hn)
  exact grid_growth hf hn hu hv hU hV

theorem tr_affine_image (e : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (A : Set (ℝ × ℝ)) :
    tr (e '' A) = tr A := by
  let h := (AffineEquiv.toContinuousAffineEquiv e).toHomeomorph
  have hull : e '' convexHull ℝ A = convexHull ℝ (e '' A) := e.toAffineMap.image_convexHull A
  have hi : e '' interior (convexHull ℝ A) = interior (e '' convexHull ℝ A) :=
    h.image_interior _
  have hb : e '' frontier (convexHull ℝ A) = frontier (e '' convexHull ℝ A) :=
    h.image_frontier _
  unfold tr
  rw [← hull, ← hi, ← hb, ← Set.image_inter e.injective, ← Set.image_inter e.injective,
    Set.ncard_image_of_injective _ e.injective, Set.ncard_image_of_injective _ e.injective]

theorem tr_linear_image (e : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (A : Set (ℝ × ℝ)) :
    tr (e '' A) = tr A := tr_affine_image e.toAffineEquiv A

theorem collinear_affine_image_iff (e : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (A : Set (ℝ × ℝ)) :
    Collinear ℝ (e '' A) ↔ Collinear ℝ A := by
  rw [collinear_iff_finrank_le_one, collinear_iff_finrank_le_one]
  have h : Submodule.map e.linear.toLinearMap (vectorSpan ℝ A) = vectorSpan ℝ (e '' A) :=
    e.toAffineMap.map_vectorSpan
  rw [← h, e.linear.finrank_map_eq]

theorem affine_image_sum (e : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (A B : Set (ℝ × ℝ)) :
    e '' (A + B) = e.linear '' A + e '' B := by
  ext z
  constructor
  · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
    exact ⟨e.linear a,⟨a,ha,rfl⟩,e b,⟨b,hb,rfl⟩,(e.map_vadd b a).symm⟩
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨a+b,⟨a,ha,b,hb,rfl⟩,e.map_vadd b a⟩

theorem linear_image_sum (e : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (A B : Set (ℝ × ℝ)) :
    e '' (A+B) = e '' A + e '' B := affine_image_sum e.toAffineEquiv A B

theorem affine_grid_of_coordinate_grid
    (e : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (A : Set (ℝ × ℝ)) (U V : Set ℝ)
    (hA : A.Finite) (hn : ¬ Collinear ℝ A)
    (hgrid : ∀ X : Set (ℝ × ℝ), X.Finite → ¬ Collinear ℝ X →
      Real.sqrt (tr X) + Real.sqrt (tr (U ×ˢ V)) ≤ Real.sqrt (tr (X + U ×ˢ V))) :
    Real.sqrt (tr A) + Real.sqrt (tr (e '' (U ×ˢ V))) ≤
      Real.sqrt (tr (A + e '' (U ×ˢ V))) := by
  let L := e.linear
  let X := L.symm '' A
  have hX : X.Finite := hA.image _
  have hNX : ¬ Collinear ℝ X :=
    fun hc => hn ((collinear_affine_image_iff L.symm.toAffineEquiv A).mp hc)
  have re : e.linear '' X = A := by
    ext a
    constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
      simpa [L] using ha
    · intro ha
      exact ⟨L.symm a,⟨a,ha,rfl⟩,L.apply_symm_apply _⟩
  have ts : tr (A + e '' (U ×ˢ V)) = tr (X + U ×ˢ V) := by
    rw [← re,← affine_image_sum,tr_affine_image]
  rw [ts,tr_affine_image,← tr_linear_image L.symm A]
  exact hgrid X hX hNX

/-- An arbitrary planar summand and an invertible affine image of a finite Cartesian grid. -/
theorem affine_grid (e : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (A : Set (ℝ × ℝ)) (U V : Set ℝ)
    (hf : A.Finite) (hn : ¬ Collinear ℝ A) (hu : U.Finite) (hv : V.Finite)
    (hc : 2 ≤ U.ncard) (hd : 2 ≤ V.ncard) :
    Real.sqrt (tr A) + Real.sqrt (tr (e '' (U ×ˢ V))) ≤ Real.sqrt (tr (A + e '' (U ×ˢ V))) :=
  affine_grid_of_coordinate_grid e A U V hf hn (fun _ h n => one_grid h n hu hv hc hd)

/-- The additional triangles contributed by a finite set of shifts along the diagonal. -/
theorem diagonal_growth {A : Set (ℝ × ℝ)} {W : Set ℝ} (hf : A.Finite) (hn : ¬ Collinear ℝ A)
    (hw : W.Finite) (hc : 2 ≤ W.ncard) :
    tr A + 2*((W.ncard:ℝ)-1)*((((fun a : ℝ×ℝ => a.1+a.2) '' A).ncard:ℝ)-1) ≤
      tr (A + (fun w : ℝ => (w,-w)) '' W) := by
  let e : (ℝ×ℝ) ≃ₗ[ℝ] (ℝ×ℝ) := {
    toFun := fun a => (a.1,a.1+a.2)
    invFun := fun a => (a.1,a.2-a.1)
    left_inv := by rintro ⟨x,y⟩; simp
    right_inv := by rintro ⟨x,y⟩; simp
    map_add' := by rintro ⟨a,b⟩ ⟨c,d⟩; ext <;> dsimp <;> ring
    map_smul' := by rintro r ⟨x,y⟩; ext <;> dsimp <;> ring }
  have h := (axis_growth (e '' A) W (hf.image _) hw
    (fun k => hn ((collinear_affine_image_iff e.toAffineEquiv A).mp k)) hc).1
  have he : Prod.snd '' (e '' A) = (fun a : ℝ×ℝ => a.1+a.2) '' A := by rw [Set.image_image]; rfl
  have eg : e '' ((fun w : ℝ => (w,-w)) '' W) = W ×ˢ ({0}:Set ℝ) := by
    ext z
    constructor
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨hw,by change w+ -w=0; simp⟩
    · rintro ⟨h₁,h₂⟩
      refine ⟨(z.1,-z.1),⟨z.1,h₁,rfl⟩,?_⟩
      refine Prod.ext ?_ ?_
      · rfl
      change z.1+ -z.1=z.2
      rw [add_neg_cancel]
      exact (show z.2=0 from h₂).symm
  rwa [he, ← eg, ← linear_image_sum, tr_linear_image, tr_linear_image] at h

/-- The mixed lower bound before imposing any lattice-spacing hypotheses. -/
theorem three_direction_growth {A : Set (ℝ × ℝ)} {U V W : Set ℝ}
    (hf : A.Finite) (hn : ¬ Collinear ℝ A) (hu : U.Finite) (hv : V.Finite) (hw : W.Finite)
    (cu : 2 ≤ U.ncard) (cv : 2 ≤ V.ncard) (cw : 2 ≤ W.ncard)
    (cs : 2 ≤ ((fun a : ℝ×ℝ => a.1+a.2) '' A).ncard) :
    let p := (U.ncard:ℝ)-1
    let q := (V.ncard:ℝ)-1
    let r := (W.ncard:ℝ)-1
    tr A + 2*(p*q+p*r+q*r) + 2*(p*(((Prod.snd '' A).ncard:ℝ)-1)
      + q*(((Prod.fst '' A).ncard:ℝ)-1)
      + r*((((fun a : ℝ×ℝ => a.1+a.2) '' A).ncard:ℝ)-1)) ≤
      tr (A + (U ×ˢ V) + ((fun w : ℝ => (w,-w)) '' W)) := by
  dsimp only
  let f := fun a : ℝ×ℝ => a.1+a.2
  let K := A + (U ×ˢ V)
  have ku : U.Nonempty := (Set.ncard_pos hu).mp (by omega)
  have kv : V.Nonempty := (Set.ncard_pos hv).mp (by omega)
  have kn : ¬ Collinear ℝ K := sum_noncollinear hn (ku.prod kv)
  have kf : K.Finite := hf.add (hu.prod hv)
  have ep : f '' K = ((f '' A) + U) + V := by
    ext x
    constructor
    · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
      exact ⟨f a+b.1,⟨f a,⟨a,ha,rfl⟩,b.1,hb.1,rfl⟩,b.2,hb.2,by dsimp [f]; ring⟩
    · rintro ⟨_,⟨_,⟨a,ha,rfl⟩,u,hu,rfl⟩,v,hv,rfl⟩
      exact ⟨a+(u,v),⟨a,ha,(u,v),⟨hu,hv⟩,rfl⟩,by dsimp [f]; ring⟩
  have su := line_sum _ _ (hf.image f) hu cs cu
  have s₀ : (2:ℝ) ≤ (f '' A).ncard := by exact_mod_cast cs
  have u₀ : (2:ℝ) ≤ U.ncard := by exact_mod_cast cu
  have s₁ : (2:ℝ) ≤ (f '' A + U).ncard := by linarith
  have sv := line_sum _ _ ((hf.image f).add hu) hv (by exact_mod_cast s₁) cv
  rw [← ep] at sv
  have g := grid_growth hf hn hu hv cu cv
  have d := diagonal_growth kf kn hw cw
  change _ ≤ tr K at g
  change tr K + 2*((W.ncard:ℝ)-1)*(((f '' K).ncard:ℝ)-1) ≤ _ at d
  have w₀ : (2:ℝ) ≤ W.ncard := by exact_mod_cast cw
  have sb : ((f '' A).ncard:ℝ)+U.ncard+V.ncard-2 ≤ (f '' K).ncard := by linarith
  change tr A + _ + 2*(_+_+_ * (((f '' A).ncard:ℝ)-1)) ≤ tr (K + _)
  nlinarith [mul_nonneg (sub_nonneg.mpr sb) (show 0 ≤ (W.ncard:ℝ)-1 by linarith)]

open Finset

private def chainIndex {m n : ℕ} (p : Fin m × Fin n) : ℕ :=
  min p.2.val (m-1-p.1.val)

private theorem chain_comparable {m n : ℕ} {p q : Fin m × Fin n}
    (he : chainIndex p = chainIndex q) :
    (p.1 ≤ q.1 ∧ p.2 ≤ q.2) ∨ (q.1 ≤ p.1 ∧ q.2 ≤ p.2) := by
  have hx := p.1.isLt
  have hy := q.1.isLt
  change (p.1.val ≤ q.1.val ∧ p.2.val ≤ q.2.val) ∨
    (q.1.val ≤ p.1.val ∧ q.2.val ≤ p.2.val)
  unfold chainIndex at he
  by_cases h₁ : p.2.val ≤ m-1-p.1.val <;> by_cases h₂ : q.2.val ≤ m-1-q.1.val <;>
    simp only [min_def, h₁, h₂, if_true, if_false] at he <;> omega

private theorem chainIndex_bounds {m n : ℕ} (p : Fin m × Fin n) :
    chainIndex p ≤ p.2.val ∧ chainIndex p ≤ m-1-p.1.val :=
  ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

def threeProjectionCount (m n k : ℕ) : ℕ :=
  ∑ r ∈ range (min m n), min k (m+n-1-2*r)

/-- A chain of rank pairs has strictly increasing sums. Counting its allowable levels
and its length bounds every subset of a sorted coordinate rectangle. -/
theorem sorted_rectangle_count {m n : ℕ} (S : Finset (Fin m × Fin n)) (Z : Finset ℝ)
    (f : Fin m → ℝ) (g : Fin n → ℝ) (hf : StrictMono f) (hg : StrictMono g)
    (hZ : ∀ p ∈ S, f p.1 + g p.2 ∈ Z) : S.card ≤ threeProjectionCount m n Z.card := by
  classical
  have hcover : Set.MapsTo chainIndex (S : Set (Fin m × Fin n)) (range (min m n) : Finset ℕ) := by
    intro p _
    apply Finset.mem_range.mpr
    have hx := p.1.isLt
    have hy := p.2.isLt
    have ⟨h₁,h₂⟩ := chainIndex_bounds p
    exact lt_min (by omega) (by omega)
  unfold threeProjectionCount
  rw [card_eq_sum_card_fiberwise hcover]
  apply Finset.sum_le_sum
  intro r _
  let T := S.filter (fun p => chainIndex p = r)
  change T.card ≤ min Z.card (m+n-1-2*r)
  have inT {p : Fin m × Fin n} (hp : p ∈ T) : p ∈ S ∧ chainIndex p = r :=
    mem_filter.mp hp
  apply le_min
  · apply card_le_card_of_injOn (fun p : Fin m × Fin n => f p.1 + g p.2)
    · intro p hp
      exact hZ p (inT hp).1
    · intro p hp q hq he
      have eq_if_le (a b : Fin m × Fin n)
          (hx : a.1 ≤ b.1) (hy : a.2 ≤ b.2) (h : f a.1 + g a.2 = f b.1 + g b.2) : a = b := by
        have hx' := hf.monotone hx
        have hy' := hg.monotone hy
        exact Prod.ext (hf.injective (by linarith)) (hg.injective (by linarith))
      rcases chain_comparable ((inT hp).2.trans (inT hq).2.symm) with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · exact eq_if_le p q hx hy he
      · exact (eq_if_le q p hx hy he.symm).symm
  · rw [← card_range (m+n-1-2*r)]
    apply card_le_card_of_injOn (fun p : Fin m × Fin n => p.1.val + p.2.val - r)
    · intro p hp
      apply Finset.mem_range.mpr
      change p.1.val + p.2.val - r < m+n-1-2*r
      have h₁ := p.1.isLt
      have h₂ := p.2.isLt
      have ⟨h₃,h₄⟩ := chainIndex_bounds p
      have h₅ := (inT hp).2
      omega
    · intro p hp q hq he
      have h₁ := (chainIndex_bounds p).1
      have h₂ := (chainIndex_bounds q).1
      have h₃ := (inT hp).2
      have h₄ := (inT hq).2
      change p.1.val + p.2.val - r = q.1.val + q.2.val - r at he
      rcases chain_comparable (h₃.trans h₄.symm) with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · change p.1.val ≤ q.1.val at hx
        change p.2.val ≤ q.2.val at hy
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · change q.1.val ≤ p.1.val at hx
        change q.2.val ≤ p.2.val at hy
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- An arbitrary finite set with specified real x, y, and x+y levels. -/
theorem three_real_projection_count (A : Finset (ℝ × ℝ)) (X Y Z : Finset ℝ)
    (hA : ∀ p ∈ A, p.1 ∈ X ∧ p.2 ∈ Y ∧ p.1 + p.2 ∈ Z) :
    A.card ≤ threeProjectionCount X.card Y.card Z.card := by
  classical
  let f := X.orderEmbOfFin rfl
  let g := Y.orderEmbOfFin rfl
  let S := (univ : Finset (Fin X.card × Fin Y.card)).filter
    (fun p => f p.1 + g p.2 ∈ Z)
  have hs := sorted_rectangle_count S Z f g f.strictMono g.strictMono
    (fun p hp => (mem_filter.mp hp).2)
  let pair := fun p : Fin X.card × Fin Y.card => (f p.1,g p.2)
  have hsub : A ⊆ S.image pair := by
    intro p hp
    obtain ⟨hx,hy,hz⟩ := hA p hp
    let i := (X.orderIsoOfFin rfl).symm ⟨p.1,hx⟩
    let j := (Y.orderIsoOfFin rfl).symm ⟨p.2,hy⟩
    have hi : f i = p.1 := congrArg Subtype.val ((X.orderIsoOfFin rfl).apply_symm_apply ⟨p.1,hx⟩)
    have hj : g j = p.2 := congrArg Subtype.val ((Y.orderIsoOfFin rfl).apply_symm_apply ⟨p.2,hy⟩)
    apply mem_image.mpr
    refine ⟨(i,j), mem_filter.mpr ⟨mem_univ _,?_⟩, ?_⟩
    · simpa only [hi,hj] using hz
    · exact Prod.ext hi hj
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hs)



open Set


private theorem set_three_projection_count (A : Set (ℝ × ℝ)) (X Y Z : Set ℝ)
    (ha : A.Finite) (hx : X.Finite) (hy : Y.Finite) (hz : Z.Finite)
    (hcover : ∀ p ∈ A, p.1 ∈ X ∧ p.2 ∈ Y ∧ p.1 + p.2 ∈ Z) :
    A.ncard ≤ threeProjectionCount X.ncard Y.ncard Z.ncard := by
  classical
  have H := three_real_projection_count ha.toFinset hx.toFinset hy.toFinset hz.toFinset (by
    intro p hp
    obtain ⟨h1,h2,h3⟩ := hcover p (ha.mem_toFinset.mp hp)
    exact ⟨hx.mem_toFinset.mpr h1,hy.mem_toFinset.mpr h2,hz.mem_toFinset.mpr h3⟩)
  simpa only [← Set.ncard_eq_toFinset_card] using H

private theorem interior_level_mem (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (hs : Function.Surjective f)
    {A : Set (ℝ × ℝ)} {X : Set ℝ} (hc : ∀ p ∈ A, f p ∈ X)
    {p : ℝ × ℝ} (hp : p ∈ A ∩ interior (convexHull ℝ A)) :
    f p ∈ X ∩ interior (convexHull ℝ X) := by
  refine ⟨hc p hp.1,?_⟩
  have sub : f '' A ⊆ X := by
    rintro _ ⟨q,hq,rfl⟩
    exact hc q hq
  apply interior_mono (convexHull_mono sub)
  rw [← f.image_convexHull]
  exact (f.isOpenMap_of_finiteDimensional hs).image_interior_subset _ ⟨p,hp.2,rfl⟩

/-- The triangulation count is bounded by two chain sums, one for all points and one
for the interior points, which avoid both extreme levels in all three directions. -/
theorem triangulation_three_projection_bound (A : Set (ℝ × ℝ)) (X Y Z : Set ℝ)
    (ha : A.Finite) (hx : X.Finite) (hy : Y.Finite) (hz : Z.Finite)
    (hcX : 2 ≤ X.ncard) (hcY : 2 ≤ Y.ncard) (hcZ : 2 ≤ Z.ncard)
    (hcover : ∀ p ∈ A, p.1 ∈ X ∧ p.2 ∈ Y ∧ p.1 + p.2 ∈ Z) :
    tr A ≤ (threeProjectionCount X.ncard Y.ncard Z.ncard : ℝ) +
      (threeProjectionCount (X.ncard-2) (Y.ncard-2) (Z.ncard-2) : ℝ) - 2 := by
  have h0 := set_three_projection_count A X Y Z ha hx hy hz hcover
  let trim := fun E : Set ℝ => E ∩ interior (convexHull ℝ E)
  have ht (E : Set ℝ) (h : E.Finite) (hk : 2 ≤ E.ncard) :
      (trim E).ncard = E.ncard - 2 := by
    have hc := axis_count E h hk
    change (E ∩ interior (convexHull ℝ E)).ncard = E.ncard - 2
    omega
  let f := LinearMap.fst ℝ ℝ ℝ
  let g := LinearMap.snd ℝ ℝ ℝ
  have h1 := set_three_projection_count (A ∩ interior (convexHull ℝ A)) (trim X) (trim Y) (trim Z)
    (ha.inter_of_left _) (hx.inter_of_left _) (hy.inter_of_left _) (hz.inter_of_left _) (by
      intro p hp
      refine ⟨interior_level_mem f (fun t => ⟨(t,0),rfl⟩) (fun q hq => (hcover q hq).1) hp,
        interior_level_mem g (fun t => ⟨(0,t),rfl⟩) (fun q hq => (hcover q hq).2.1) hp,?_⟩
      apply interior_level_mem (f+g) (fun t => ⟨(t,0),?_⟩) (fun q hq => (hcover q hq).2.2) hp
      change t+0=t
      simp)
  rw [ht X hx hcX, ht Y hy hcY, ht Z hz hcZ] at h1
  rw [triangulation_count A ha]
  gcongr




private def cornerLoss : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 => cornerLoss n + (n+2)

private theorem cornerLoss_step (n : ℕ) : cornerLoss n = cornerLoss (n-2) + n := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n <;> rfl

private theorem cornerLoss_square (n : ℕ) : n*n+2*n ≤ 4 * cornerLoss n := by
  match n with
  | 0 => decide
  | 1 => decide
  | n+2 =>
    have h := cornerLoss_square n
    rw [cornerLoss]
    nlinarith

private theorem threeProjectionCount_step (m n k : ℕ) :
    threeProjectionCount (m+1) (n+1) k = threeProjectionCount m n k + min k (m+n+1) := by
  unfold threeProjectionCount
  have hr : min (m+1) (n+1) = min m n + 1 := by omega
  rw [hr, Finset.sum_range_succ']
  have hlast : m+1+(n+1)-1-2*0 = m+n+1 := by omega
  rw [hlast]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  omega

private theorem threeProjectionCount_with_loss (m n k : ℕ) (h₁ : m ≤ n) (h₂ : n ≤ k) :
    threeProjectionCount m n k + cornerLoss (m+n-1-k) = m*n := by
  induction m generalizing n with
  | zero =>
    have hd : n-1-k = 0 := by omega
    simp [threeProjectionCount,hd,cornerLoss]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h := ih n (by omega) (by omega)
      rw [threeProjectionCount_step]
      have he : m+1+(n+1)-1-k = m+n+1-k := by omega
      rw [he]
      by_cases hle : m+n+1 ≤ k
      · have h0 : m+n+1-k=0 := by omega
        have h0' : m+n-1-k=0 := by omega
        rw [h0,min_eq_right hle,cornerLoss] 
        rw [h0',cornerLoss] at h
        nlinarith
      · have h0 : m+n-1-k = m+n+1-k-2 := by omega
        rw [cornerLoss_step (m+n+1-k), ← h0, min_eq_left (by omega)]
        have he' : m+n+1 = k + (m+n+1-k) := by omega
        nlinarith

theorem threeProjectionCount_quadratic (m n k : ℕ) (hmn : m ≤ n) (hnk : n ≤ k) :
    2*(threeProjectionCount (m+2) (n+2) (k+2) + threeProjectionCount m n k) +
      (m+n+1-k)^2 ≤ 4*(m+1)*(n+1)+4 := by
  have h1 := threeProjectionCount_with_loss (m+2) (n+2) (k+2) (by omega) (by omega)
  have h2 := threeProjectionCount_with_loss m n k hmn hnk
  have d1 : m+2+(n+2)-1-(k+2) = m+n+1-k := by omega
  have d2 : m+n-1-k = m+n+1-k-2 := by omega
  rw [d1] at h1
  rw [d2] at h2
  have hc := cornerLoss_step (m+n+1-k)
  have hs := cornerLoss_square (m+n+1-k)
  nlinarith


open Set


/-- When the three projection counts are sorted, the chain sums give the area bound
for the rectangle clipped by a centered diagonal strip. -/
theorem triangulation_three_projection_quadratic (A : Set (ℝ × ℝ)) (X Y Z : Set ℝ)
    (ha : A.Finite) (hx : X.Finite) (hy : Y.Finite) (hz : Z.Finite)
    (h2 : 2 ≤ X.ncard) (hxy : X.ncard ≤ Y.ncard) (hyz : Y.ncard ≤ Z.ncard)
    (hcover : ∀ p ∈ A, p.1 ∈ X ∧ p.2 ∈ Y ∧ p.1 + p.2 ∈ Z) :
    tr A ≤ 2 * ((X.ncard:ℝ)-1) * ((Y.ncard:ℝ)-1) -
      (((X.ncard+Y.ncard-1-Z.ncard : ℕ) : ℝ)^2)/2 := by
  have ht := triangulation_three_projection_bound A X Y Z ha hx hy hz h2 (by omega)
    (by omega) hcover
  let m := X.ncard-2
  let n := Y.ncard-2
  let k := Z.ncard-2
  have hm : X.ncard=m+2 := by dsimp [m]; omega
  have hn : Y.ncard=n+2 := by dsimp [n]; omega
  have hk : Z.ncard=k+2 := by dsimp [k]; omega
  have hi := threeProjectionCount_quadratic m n k (by omega) (by omega)
  have hr : 2*((threeProjectionCount (m+2) (n+2) (k+2) : ℝ) + threeProjectionCount m n k) +
      ((m+n+1-k : ℕ) : ℝ)^2 ≤ 4*((m:ℝ)+1)*((n:ℝ)+1)+4 := by exact_mod_cast hi
  rw [hm,hn,hk] at ht ⊢
  simp only [Nat.add_sub_cancel] at ht
  have hd : m+2+(n+2)-1-(k+2) = m+n+1-k := by omega
  rw [hd]
  simp only [Nat.cast_add, Nat.cast_ofNat]
  nlinarith

private theorem mixed_positive_p (p q r u v w : ℝ) (hp : 0<p) (hQ : 0≤p*q+p*r+q*r) :
    4*(p*q+p*r+q*r)*(u*v+u*w+v*w) ≤ (p*(v+w)+q*(u+w)+r*(u+v))^2 := by
  let E := p*v-q*u
  let F := p*w-r*u
  let Q := p*q+p*r+q*r
  let D := (p*(v+w)+q*(u+w)+r*(u+v))^2 - 4*Q*(u*v+u*w+v*w)
  have hprod : 0 ≤ p^2*D := by
    by_cases h : 0 ≤ E*F
    · have id : p^2*D = ((p+r)*E-(p+q)*F)^2 + 4*p^2*(E*F) := by dsimp [D,Q,E,F]; ring
      rw [id]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) h)
    · have id : p^2*D = ((p+r)*E+(p+q)*F)^2 - 4*Q*(E*F) := by dsimp [D,Q,E,F]; ring
      rw [id]
      have hz : (4:ℝ)*Q*(E*F) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by norm_num) hQ) (le_of_not_ge h)
      linarith only [hz,sq_nonneg ((p+r)*E+(p+q)*F)]
  by_contra! h
  exact (not_lt_of_ge hprod) (mul_neg_of_pos_of_neg (sq_pos_of_pos hp) (sub_neg.mpr h))

/-- Reverse Cauchy inequality for the three planar segment directions. The second
triple may take arbitrary real values. -/
theorem three_direction_mixed_square (p q r u v w : ℝ) (hp : 0≤p) (hq : 0≤q) (hr : 0≤r) :
    4*(p*q+p*r+q*r)*(u*v+u*w+v*w) ≤ (p*(v+w)+q*(u+w)+r*(u+v))^2 := by
  rcases eq_or_lt_of_le hp with h | h
  · subst p
    rcases eq_or_lt_of_le hq with hq | hq
    · subst q
      simp [sq_nonneg]
    · have h := mixed_positive_p q 0 r v u w hq (by positivity)
      simpa only [zero_mul, mul_zero, zero_add, add_zero, add_comm, add_left_comm, add_assoc,
        mul_comm, mul_left_comm, mul_assoc] using h
  · exact mixed_positive_p p q r u v w h (by positivity)

/-- The mixed bound for sorted projection widths and their clipped rectangle. -/
theorem mixed_clipped_widths (p q r a b c T : ℝ) (hp : 0≤p) (hq : 0≤q) (hr : 0≤r)
    (ha : 0≤a) (hab : a≤b) (hbc : b≤c)
    (hT : T ≤ 2*a*b-(max 0 (a+b-c))^2/2) :
    2*(p*q+p*r+q*r)*T ≤ (p*b+q*a+r*c)^2 := by
  let d := max 0 (a+b-c)
  have hd : 0≤d := le_max_left _ _
  have hdc : a+b-c≤d := le_max_right _ _
  have hda : d≤a := max_le ha (by linarith)
  let u := a-d/2
  let v := b-d/2
  let w := d/2
  have hu : 0≤u := by dsimp [u]; linarith
  have hv : 0≤v := by dsimp [v]; linarith
  have hw : 0≤w := by dsimp [w]; linarith
  have htr : T ≤ 2*(u*v+u*w+v*w) := by
    change T ≤ 2*a*b-d^2/2 at hT
    dsimp [u,v,w]
    nlinarith only [hT]
  have c₁ : v+w=b := by dsimp [v,w]; ring
  have c₂ : u+w=a := by dsimp [u,w]; ring
  have c₃ : u+v≤c := by dsimp [u,v]; linarith
  have hM : p*(v+w)+q*(u+w)+r*(u+v) ≤ p*b+q*a+r*c := by
    rw [c₁,c₂]
    gcongr
  have hz : 0≤p*(v+w)+q*(u+w)+r*(u+v) := by positivity
  calc
    2*(p*q+p*r+q*r)*T ≤ 2*(p*q+p*r+q*r)*(2*(u*v+u*w+v*w)) :=
      mul_le_mul_of_nonneg_left htr (by positivity)
    _ = 4*(p*q+p*r+q*r)*(u*v+u*w+v*w) := by ring
    _ ≤ _ := three_direction_mixed_square p q r u v w hp hq hr
    _ ≤ _ := pow_le_pow_left₀ hz hM 2


theorem three_projection_mixed_bound (A : Set (ℝ × ℝ)) (X Y Z : Set ℝ)
    (ha : A.Finite) (hx : X.Finite) (hy : Y.Finite) (hz : Z.Finite)
    (h2 : 2 ≤ X.ncard) (hxy : X.ncard ≤ Y.ncard) (hyz : Y.ncard ≤ Z.ncard)
    (hcover : ∀ s ∈ A, s.1 ∈ X ∧ s.2 ∈ Y ∧ s.1 + s.2 ∈ Z)
    (p q r : ℝ) (hp : 0≤p) (hq : 0≤q) (hr : 0≤r) :
    2*(p*q+p*r+q*r)*tr A ≤
      (p*((Y.ncard:ℝ)-1)+q*((X.ncard:ℝ)-1)+r*((Z.ncard:ℝ)-1))^2 := by
  have ht := triangulation_three_projection_quadratic A X Y Z ha hx hy hz h2 hxy hyz hcover
  have x2 : (2:ℝ) ≤ X.ncard := by exact_mod_cast h2
  have xy : (X.ncard:ℝ) ≤ Y.ncard := by exact_mod_cast hxy
  have yz : (Y.ncard:ℝ) ≤ Z.ncard := by exact_mod_cast hyz
  apply mixed_clipped_widths p q r _ _ _ _ hp hq hr (by linarith) (by linarith) (by linarith)
  have e : ((X.ncard+Y.ncard-1 : ℕ):ℝ) = (X.ncard:ℝ)+Y.ncard-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ X.ncard+Y.ncard), Nat.cast_add, Nat.cast_one]
  have hv : ((X.ncard+Y.ncard-1-Z.ncard : ℕ) : ℝ) =
      max 0 (((X.ncard:ℝ)-1)+((Y.ncard:ℝ)-1)-((Z.ncard:ℝ)-1)) := by
    by_cases h : Z.ncard ≤ X.ncard+Y.ncard-1
    · have hh : (Z.ncard:ℝ) ≤ ((X.ncard+Y.ncard-1 : ℕ):ℝ) := by exact_mod_cast h
      rw [Nat.cast_sub h,e,max_eq_right (by linarith)]
      ring
    · have h' : X.ncard+Y.ncard-1 ≤ Z.ncard := by omega
      have hh : ((X.ncard+Y.ncard-1 : ℕ):ℝ) ≤ (Z.ncard:ℝ) := by exact_mod_cast h'
      rw [Nat.sub_eq_zero_of_le h',Nat.cast_zero,max_eq_left (by linarith)]
  rwa [← hv]

end PlanarTriangulations
