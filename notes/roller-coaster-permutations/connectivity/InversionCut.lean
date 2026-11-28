import Mathlib

namespace RollerCoaster

def inversionGraph {n : ℕ} (π : Equiv.Perm (Fin n)) : SimpleGraph (Fin n) where
  Adj i j := (i < j ∧ π j < π i) ∨ (j < i ∧ π i < π j)
  symm := ⟨fun _ _ h ↦ Or.elim h Or.inr Or.inl⟩
  loopless := ⟨fun _ h ↦ Or.elim h (fun e ↦ lt_irrefl _ e.1) (fun e ↦ lt_irrefl _ e.1)⟩

private theorem inversion_reachable_down {n : ℕ} (π : Equiv.Perm (Fin n))
    (z : Fin n) (hz : z.val = 0) {v : Fin n} (hv : (inversionGraph π).Reachable z v) :
    ∀ u : Fin n, u ≤ v → (inversionGraph π).Reachable z u := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hv
  induction hv with
  | refl =>
    intro u hu
    have : u = z := Fin.ext (by change u.val ≤ z.val at hu; omega)
    subst u
    exact .rfl
  | @tail a b path edge ih =>
    intro u hu
    by_cases hua : u ≤ a
    · exact ih u hua
    have ha := ih a le_rfl
    have hb := ha.trans edge.reachable
    rcases lt_or_eq_of_le hu with hub | rfl
    · have hau : a < u := lt_of_not_ge hua
      have hba : π b < π a := by
        rcases edge with h | h
        · exact h.2
        · exact (not_lt_of_ge (hau.trans hub).le h.1).elim
      by_cases h : π u < π a
      · have he : (inversionGraph π).Adj a u := Or.inl ⟨hau,h⟩
        exact ha.trans he.reachable
      · have he : (inversionGraph π).Adj b u := Or.inr ⟨hub,hba.trans_le (le_of_not_gt h)⟩
        exact hb.trans he.reachable
    · exact hb

/-- Without a proper initial segment mapped to itself, the inversion graph is connected. -/
theorem inversionGraph_connected_of_no_cut {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 0 < n)
    (hcut : ∀ k : ℕ, 0 < k → k < n →
      ¬ ∀ i : Fin n, i.val < k ↔ (π i).val < k) : (inversionGraph π).Connected := by
  classical
  let z : Fin n := ⟨0,hn⟩
  apply ((inversionGraph π).connected_iff_exists_forall_reachable).mpr
  refine ⟨z,?_⟩
  by_contra! hnreach
  let T := Finset.univ.filter (fun i : Fin n ↦ ¬ (inversionGraph π).Reachable z i)
  have hT : T.Nonempty := by
    obtain ⟨i, hi⟩ := hnreach
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let u := T.min' hT
  have hu : ¬ (inversionGraph π).Reachable z u := (Finset.mem_filter.mp (T.min'_mem hT)).2
  have hpos : 0 < u.val := by
    by_contra! h0
    have he : u = z := Fin.ext (by change u.val = 0; omega)
    exact hu (he ▸ SimpleGraph.Reachable.rfl)
  have hreach : ∀ i : Fin n, i < u ↔ (inversionGraph π).Reachable z i := by
    intro i
    constructor
    · intro hi
      by_contra h
      have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      exact hi.not_ge (T.min'_le i hiT)
    · intro h
      by_contra! hi
      exact hu (inversion_reachable_down π z rfl h u hi)
  have hcross (i j : Fin n) (hi : i < u) (hj : u ≤ j) : π i < π j := by
    have hij := hi.trans_le hj
    by_contra! h
    have hne : π j ≠ π i := fun he ↦ hij.ne (π.injective he).symm
    have hedge : (inversionGraph π).Adj i j := Or.inl ⟨hij, lt_of_le_of_ne h hne⟩
    exact ((hreach j).mpr (((hreach i).mp hi).trans hedge.reachable)).not_ge hj
  let S := Finset.Iio u
  let V := S.image π
  have card_eq : V.card = S.card := Finset.card_image_of_injective _ π.injective
  have image_eq : V = S := by
    by_contra hne
    have h₁ : ¬ V ⊆ S := fun h ↦ hne (Finset.eq_of_subset_of_card_le h card_eq.ge)
    have h₂ : ¬ S ⊆ V := fun h ↦ hne (Finset.eq_of_subset_of_card_le h card_eq.le).symm
    obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp h₁
    obtain ⟨y,hy,hy'⟩ := Finset.not_subset.mp h₂
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    let j := π.symm y
    have hj : ¬ j ∈ S := fun hj ↦ hy' (Finset.mem_image.mpr ⟨j,hj,π.apply_symm_apply y⟩)
    have hlt := hcross i j (Finset.mem_Iio.mp hi) (le_of_not_gt fun h ↦ hj (Finset.mem_Iio.mpr h))
    have hπj : π j = y := π.apply_symm_apply y
    rw [hπj] at hlt
    exact hx' (Finset.mem_Iio.mpr (hlt.trans (Finset.mem_Iio.mp hy)))
  apply hcut u.val hpos u.isLt
  intro i
  have hi : i ∈ S ↔ π i ∈ V := by
    constructor
    · intro h
      exact Finset.mem_image.mpr ⟨i,h,rfl⟩
    · intro h
      obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
      exact π.injective he ▸ hj
  rw [image_eq] at hi
  change i < u ↔ π i < u
  simpa only [S,Finset.mem_Iio] using hi

end RollerCoaster

#print axioms RollerCoaster.inversionGraph_connected_of_no_cut
