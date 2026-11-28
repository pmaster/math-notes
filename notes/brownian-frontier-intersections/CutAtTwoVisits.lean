import Mathlib.Analysis.Convex.PathConnected

/-!
# An endpoint separator visited at most twice gives a cut time

The two visit times below may coincide. The criterion uses the portions
strictly before and strictly after a time, as in the Brownian cut-point theorem.
-/

namespace BrownianFrontiers

open Set

def CutAt {X : Type*} (w : ℝ → X) (a b t : ℝ) : Prop :=
  ∀ i ∈ Ico a t, ∀ j ∈ Ioc t b, w i ≠ w j

private theorem join_in_piece {X : Type*} [TopologicalSpace X] {w : ℝ → X}
    {a b : ℝ} {z : X} {J : Set ℝ} (hw : ContinuousOn w (Icc a b))
    (hJ : Convex ℝ J) (incl : J ⊆ Icc a b) (avoid : ∀ t ∈ J, w t ≠ z)
    {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) :
    JoinedIn ((w '' Icc a b) \ {z}) (w x) (w y) := by
  apply (((hJ.isPathConnected ⟨x, hx⟩).joinedIn x hx y hy).map_continuousOn (hw.mono incl)).mono
  rintro q ⟨t, ht, rfl⟩
  exact ⟨mem_image_of_mem w (incl ht), avoid t ht⟩

theorem cutAt_of_separated_ends {X : Type*} [TopologicalSpace X] {w : ℝ → X}
    {a b u v : ℝ} {z : X} (hw : ContinuousOn w (Icc a b))
    (hau : a < u) (huv : u ≤ v) (hvb : v < b)
    (visits : ∀ t ∈ Icc a b, w t = z ↔ t = u ∨ t = v)
    (separates : ¬ JoinedIn ((w '' Icc a b) \ {z}) (w a) (w b)) :
    CutAt w a b u ∨ CutAt w a b v := by
  classical
  have leftIncl : Ico a u ⊆ Icc a b :=
    fun _ ht => ⟨ht.1, le_trans (le_trans ht.2.le huv) hvb.le⟩
  have midIncl : Ioo u v ⊆ Icc a b :=
    fun _ ht => ⟨le_trans hau.le ht.1.le, le_trans ht.2.le hvb.le⟩
  have rightIncl : Ioc v b ⊆ Icc a b :=
    fun _ ht => ⟨le_trans (le_trans hau.le huv) ht.1.le, ht.2⟩
  have leftAvoid : ∀ t ∈ Ico a u, w t ≠ z := by
    intro t ht h
    exact ((visits t (leftIncl ht)).mp h).elim ht.2.ne (lt_of_lt_of_le ht.2 huv).ne
  have midAvoid : ∀ t ∈ Ioo u v, w t ≠ z := by
    intro t ht h
    exact ((visits t (midIncl ht)).mp h).elim ht.1.ne' ht.2.ne
  have rightAvoid : ∀ t ∈ Ioc v b, w t ≠ z := by
    intro t ht h
    exact ((visits t (rightIncl ht)).mp h).elim (lt_of_le_of_lt huv ht.1).ne' ht.1.ne'
  have left := fun {t : ℝ} (ht : t ∈ Ico a u) =>
    join_in_piece hw (convex_Ico a u) leftIncl leftAvoid (x := a) ⟨le_rfl, hau⟩ ht
  have right := fun {t : ℝ} (ht : t ∈ Ioc v b) =>
    join_in_piece hw (convex_Ioc v b) rightIncl rightAvoid ht (y := b) ⟨hvb, le_rfl⟩
  by_contra! missing
  rcases missing with ⟨hu, hv⟩
  unfold CutAt at hu hv
  push Not at hu hv
  obtain ⟨i, hi, j, hj, hij⟩ := hu
  obtain ⟨k, hk, l, hl, hkl⟩ := hv
  apply separates
  have first := left hi
  have last := right hl
  rw [hij] at first
  rw [← hkl] at last
  by_cases hright : v < j
  · exact first.trans (right ⟨hright, hj.2⟩)
  by_cases hleft : k < u
  · exact (left ⟨hk.1, hleft⟩).trans last
  have hjv : j ≠ v := by
    intro h
    exact leftAvoid i hi (hij.trans ((visits j ⟨by linarith [hj.1], hj.2⟩).mpr (Or.inr h)))
  have hku : k ≠ u := by
    intro h
    exact rightAvoid l hl (hkl.symm.trans ((visits k ⟨hk.1, by linarith [hk.2]⟩).mpr (Or.inl h)))
  exact first.trans ((join_in_piece hw (convex_Ioo u v) midIncl midAvoid
    ⟨hj.1, lt_of_le_of_ne (le_of_not_gt hright) hjv⟩
    ⟨lt_of_le_of_ne (le_of_not_gt hleft) hku.symm, hk.2⟩).trans last)

end BrownianFrontiers
