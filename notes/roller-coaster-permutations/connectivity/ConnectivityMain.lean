import ConnectivityCut
import InversionCut

namespace RollerCoaster

def permutationWord {n : ℕ} (π : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn fun i => (π i).val

private theorem actual_perm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permutationWord π).Perm (List.range n) := by
  have hv : List.ofFn (Fin.val : Fin n → ℕ) = List.range n := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp
  exact hv ▸ π.ofFn_comp_perm Fin.val

private theorem score_le_permutationMaximum {n : ℕ} {l : List ℕ}
    (h : l.Perm (List.range n)) : score l ≤ permutationMaximum n := by
  let s := {z : ℕ | ∃ l' : List ℕ, l'.Perm (List.range n) ∧ score l' = z}
  have hm : score l ∈ s := ⟨l,h,rfl⟩
  apply le_csSup (s:=s) ?_ hm
  refine ⟨((List.range n).permutations'.map score).sum,?_⟩
  rintro y ⟨z,hz,rfl⟩
  exact List.le_sum_of_mem (List.mem_map_of_mem (List.mem_permutations'.mpr hz))

private theorem no_cut_bound {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ)
    (hk : 0 < k) (hkn : k < n) (hcut : ∀ i : Fin n, i.val < k ↔ (π i).val < k)
    (best : CutProof.Best (permutationWord π))
    (bounds : ∀ (a : ℕ) (p q : List ℕ), CutProof.Best (p++q) → (p++q).Nodup →
       (∀ x ∈ p, x ≤ a) → (∀ x ∈ q, a < x) → a ∈ p → a+1 ∈ q →
       (3 ≤ p.length → a-1 ∈ p ∧ 0 < a) → (3 ≤ q.length → a+2 ∈ q) →
       p.length ≤ 2 ∧ q.length ≤ 2) : n ≤ 4 := by
  let w := permutationWord π
  let p := w.take k
  let q := w.drop k
  have hlen : w.length = n := by simp [w,permutationWord]
  have hjoin : p++q = w := List.take_append_drop _ _
  have hlenp : p.length = k := by simp [p,hlen,hkn.le]
  have hlenq : q.length = n-k := by simp [q,hlen]
  have hget (j : ℕ) (hj : j < w.length) :
      w[j] = (π ⟨j,hlen ▸ hj⟩).val := by simp [w,permutationWord]
  have htake (x : ℕ) : x ∈ p ↔ x < k := by
    rw [show p = w.take k from rfl,List.mem_take_iff_getElem]
    constructor
    · rintro ⟨j,hj,he⟩
      have hjl : j < w.length := lt_of_lt_of_le hj (min_le_right ..)
      rw [hget j hjl] at he
      exact he ▸ (hcut ⟨j,hlen ▸ hjl⟩).mp (lt_of_lt_of_le hj (min_le_left ..))
    · intro hx
      let u := π.symm ⟨x,hx.trans hkn⟩
      have hu : (π u).val = x := congrArg Fin.val (π.apply_symm_apply _)
      have huk := (hcut u).mpr (hu ▸ hx)
      have huu : u.val < w.length := hlen.symm ▸ u.isLt
      exact ⟨u.val,lt_min huk huu,(hget u.val huu).trans hu⟩
  have hn : (p++q).Nodup := hjoin ▸ (actual_perm π).nodup_iff.mpr List.nodup_range
  have dis := (List.nodup_append.mp hn).2.2
  have hdrop (x : ℕ) : x ∈ q ↔ k ≤ x ∧ x < n := by
    constructor
    · intro h
      have htot : x ∈ w := hjoin ▸ List.mem_append_right p h
      have hlt := List.mem_range.mp ((actual_perm π).mem_iff.mp htot)
      refine ⟨le_of_not_gt (fun hlt' => ?_),hlt⟩
      exact dis x ((htake x).mpr hlt') x h rfl
    · rintro ⟨hkx,hxn⟩
      have hwhole := (actual_perm π).mem_iff.mpr (List.mem_range.mpr hxn)
      change x ∈ w at hwhole
      rw [← hjoin,List.mem_append] at hwhole
      exact hwhole.resolve_left (fun h => (htake x |>.mp h).not_ge hkx)
  have b := bounds (k-1) p q (hjoin ▸ best) hn
    (fun x hx => by have := (htake x).mp hx; omega)
    (fun x hx => by have := (hdrop x).mp hx; omega)
    ((htake _).mpr (by omega)) ((hdrop _).mpr (by omega))
    (fun h => ⟨(htake _).mpr (by omega),by omega⟩)
    (fun h => (hdrop _).mpr (by omega))
  omega

/-- For n ≥ 5, every maximizer of the original subsequence run score has a
connected graph of inversions. -/
theorem inversionGraph_connected_of_max_score {n : ℕ} (hn : 5 ≤ n)
    (π : Equiv.Perm (Fin n)) (hmax : score (permutationWord π) = permutationMaximum n) :
    (inversionGraph π).Connected := by
  have hb : CutProof.Best (permutationWord π) := by
    intro y hy
    rw [hmax]
    exact score_le_permutationMaximum (hy.trans (actual_perm π))
  apply inversionGraph_connected_of_no_cut π (by omega)
  intro k hk hkn hcut
  have := no_cut_bound π k hk hkn hcut hb (CutProof.block_bounds CutProof.exchangeLaws)
  omega

end RollerCoaster

#print axioms RollerCoaster.inversionGraph_connected_of_max_score

