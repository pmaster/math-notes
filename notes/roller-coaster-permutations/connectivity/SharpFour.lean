import InversionCut
import Ratio

namespace RollerCoaster.Four

def word (π : Equiv.Perm (Fin 4)) : List ℕ := List.ofFn (fun i => (π i).val)

/-- In one-based notation this permutation is 2143. -/
def witness : Equiv.Perm (Fin 4) := (Equiv.swap 0 1).trans (Equiv.swap 2 3)

private def atPos (l : List ℕ) (i : Fin 4) : ℕ := l[i.val]?.getD 0

@[simp] private theorem atPos_word (π : Equiv.Perm (Fin 4)) (i : Fin 4) :
    atPos (word π) i = (π i).val := by
  fin_cases i <;> rfl

private theorem word_perm (π : Equiv.Perm (Fin 4)) : (word π).Perm (List.range 4) := by
  exact π.ofFn_comp_perm Fin.val

private def cut (l : List ℕ) : Prop :=
  ∃ k : Fin 4, 0 < k.val ∧ ∀ i : Fin 4, i.val < k.val ↔ atPos l i < k.val

private instance (l : List ℕ) : Decidable (cut l) := by unfold cut; infer_instance

private theorem table :
    ∀ l ∈ (List.range 4).permutations',
      score l ≤ 11 ∧ (score l = 11 → (cut l ↔ l = [1,0,3,2])) := by decide +kernel

theorem witness_word : word witness = [1,0,3,2] := by decide +kernel

theorem witness_score : score (word witness) = 11 := by decide +kernel

theorem upper_bound (l : List ℕ) (hl : l.Perm (List.range 4)) : score l ≤ 11 :=
  (table l (List.mem_permutations'.mpr hl)).1

theorem maximum_four : permutationMaximum 4 = 11 := by
  let s := {z : ℕ | ∃ l : List ℕ, l.Perm (List.range 4) ∧ score l = z}
  have hm : 11 ∈ s := ⟨word witness,word_perm witness,witness_score⟩
  have hub : ∀ z ∈ s, z ≤ 11 := by
    rintro _ ⟨l,hl,rfl⟩
    exact upper_bound l hl
  exact le_antisymm (csSup_le ⟨11,hm⟩ hub) (le_csSup ⟨11,hub⟩ hm)

theorem witness_disconnected : ¬ (inversionGraph witness).Connected := by
  have step : ∀ i j : Fin 4, (inversionGraph witness).Adj i j → (i.val < 2 ↔ j.val < 2) := by
    change ∀ i j : Fin 4,
      ((i < j ∧ witness j < witness i) ∨ (j < i ∧ witness i < witness j)) → (i.val < 2 ↔ j.val < 2)
    decide +kernel
  intro h
  have reach := h.preconnected (0 : Fin 4) 2
  rw [SimpleGraph.reachable_iff_reflTransGen] at reach
  have preserved {i j : Fin 4} (p : Relation.ReflTransGen (inversionGraph witness).Adj i j) :
      i.val < 2 ↔ j.val < 2 := by
    induction p with
    | refl => rfl
    | tail p e ih => exact ih.trans (step _ _ e)
  exact (by decide : ¬(2 : Fin 4).val < 2) ((preserved reach).mp (by decide))

/-- The inversion graph and the score both occur in this finite characterization. -/
theorem classify (π : Equiv.Perm (Fin 4)) :
    (score (word π) = 11 ∧ ¬ (inversionGraph π).Connected) ↔ π = witness := by
  constructor
  · rintro ⟨hm,hg⟩
    have hcut : cut (word π) := by
      by_contra hnc
      apply hg
      apply inversionGraph_connected_of_no_cut π (by decide)
      intro k hk hn hall
      apply hnc
      exact ⟨⟨k,hn⟩,hk,fun i => by simpa using hall i⟩
    have hw := ((table (word π) (List.mem_permutations'.mpr (word_perm π))).2 hm).mp hcut
    have he := hw.trans witness_word.symm
    ext i
    simpa using congrArg (fun l => atPos l i) he
  · rintro rfl
    exact ⟨witness_score,witness_disconnected⟩

theorem unique_disconnected_maximizer (π : Equiv.Perm (Fin 4)) :
    (score (word π) = permutationMaximum 4 ∧ ¬ (inversionGraph π).Connected) ↔
      π = witness := by
  simpa only [maximum_four] using classify π

end RollerCoaster.Four

#print axioms RollerCoaster.Four.classify
#print axioms RollerCoaster.Four.upper_bound
#print axioms RollerCoaster.Four.witness_score
#print axioms RollerCoaster.Four.unique_disconnected_maximizer
