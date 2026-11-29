import Mathlib

namespace OMA.S_oeis_a224342
open scoped Classical

/-- Split a positive ordered composition at its first part. -/
noncomputable def count (allowed : Set ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => ∑ i : Fin (n+1),
      if i.val+1 ∈ allowed then count allowed (n-i.val) else 0
termination_by n => n
decreasing_by omega

/-- Index zero here is the source's first positive input. -/
noncomputable def transform (s : ℕ → ℕ) (j : ℕ) : ℕ :=
  count (Set.range s) (j+1)

/-- Coordinatewise limits along the even and odd iterates, allowing either phase. -/
def convergesToPair (s a b : ℕ → ℕ) : Prop :=
  ∃ flip : Bool, ∀ j, ∃ N : ℕ, ∀ t ≥ N,
    (transform^[2*t]) s j = (if flip then b j else a j) ∧
    (transform^[2*t+1]) s j = (if flip then a j else b j)

/-- The universal convergence assertion, with the two positive-size second
terms prescribed in the published table. -/
def universalClaim : Prop := ∃ a b : ℕ → ℕ,
  a 0 = 1 ∧ b 0 = 1 ∧ a 1 = 2 ∧ b 1 = 2 ∧ a 2 = 4 ∧ b 2 = 3 ∧
  transform a = b ∧ transform b = a ∧ ∀ s : ℕ → ℕ, convergesToPair s a b

theorem main : ¬ universalClaim := by
  have hc (n : ℕ) : count ({1} : Set ℕ) n = 1 := by
    induction n with
    | zero => rw [count]
    | succ n ih =>
      rw [count, Finset.sum_eq_single (0 : Fin (n+1))]
      · simpa using ih
      · intro i hi hne
        have h : i.val ≠ 0 := fun h0 => hne (Fin.ext h0)
        simp [h]
      · simp
  let ones : ℕ → ℕ := fun _ => 1
  have range_ones : Set.range ones = ({1} : Set ℕ) := by
    ext x
    simp [ones]
  have fix_ones : transform ones = ones := by
    funext j
    simp [transform, range_ones, hc, ones]
  rintro ⟨a,b,_,_,ha,hb,_,_,_,_,hall⟩
  obtain ⟨flip,h⟩ := hall ones
  obtain ⟨N,hN⟩ := h 1
  have e := (hN N le_rfl).1
  rw [Function.iterate_fixed fix_ones] at e
  cases flip <;> simp [ones, ha, hb] at e

def tableA : Fin 6 → ℕ := ![1,2,4,7,13,25]
def tableB : Fin 16 → ℕ := ![1,2,3,6,10,18,32,57,101,179,318,564,1002,1778,3157,5604]

/-- Existence of any mutually counting sequences extending the source data
through the first obstruction. -/
def reciprocalTables : Prop := ∃ a b : ℕ → ℕ,
  (∀ i : Fin 6, a i = tableA i) ∧ (∀ i : Fin 16, b i = tableB i) ∧
  transform a = b ∧ transform b = a

private def smallParts : List ℕ := [1,2,4,7,13]
private def values (n : ℕ) : ℕ :=
  [1,1,2,3,6,10,18,32,57,101,179,318,564,1002,1778,3157,5603].getD n 0

private theorem smallStep (n : ℕ) (h : n < 16) :
    values (n+1) = ∑ i : Fin (n+1),
      if i.val+1 ∈ smallParts then values (n-i.val) else 0 := by
  interval_cases n <;> decide

private theorem monotone_count (s : Set ℕ) (h : 1 ∈ s) : Monotone (count s) := by
  apply monotone_nat_of_le_succ
  intro n
  conv_rhs => rw [count]
  have bound := Finset.single_le_sum
    (f := fun i : Fin (n+1) => if i.val+1 ∈ s then count s (n-i.val) else 0)
    (s := Finset.univ) (fun i _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (n+1)))
  simpa [h] using bound

theorem no_reciprocal_tables : ¬ reciprocalTables := by
  rintro ⟨a,b,ha,hb,hab,hba⟩
  have a0 : a 0 = 1 := ha 0
  have a1 : a 1 = 2 := ha 1
  have a2 : a 2 = 4 := ha 2
  have a3 : a 3 = 7 := ha 3
  have a4 : a 4 = 13 := ha 4
  have a5 : a 5 = 25 := ha 5
  have b0 : b 0 = 1 := hb 0
  have b15 : b 15 = 5604 := hb 15
  have monot : Monotone a := by
    rw [← hba]
    intro i j hij
    exact monotone_count (Set.range b) ⟨0,b0⟩ (Nat.succ_le_succ hij)
  have small (j : ℕ) (hj : j ≤ 16) : j ∈ Set.range a ↔ j ∈ smallParts := by
    simp only [smallParts, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨k,rfl⟩
      by_cases hk : k < 5
      · interval_cases k <;> omega
      · have := monot (show 5 ≤ k by omega)
        omega
    · rintro (rfl|rfl|rfl|rfl|rfl)
      · exact ⟨0,a0⟩
      · exact ⟨1,a1⟩
      · exact ⟨2,a2⟩
      · exact ⟨3,a3⟩
      · exact ⟨4,a4⟩
  have calcCount (m : ℕ) (hm : m ≤ 16) : count (Set.range a) m = values m := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      cases m with
      | zero => rw [count]; rfl
      | succ n =>
        rw [count, smallStep n (by omega)]
        apply Finset.sum_congr rfl
        intro i _
        have hbnd := i.isLt
        rw [small (i.val+1) (by omega)]
        by_cases hmem : i.val+1 ∈ smallParts
        · simp only [if_pos hmem]
          exact ih _ (by omega) (by omega)
        · simp [hmem]
  have actual : b 15 = 5603 := by
    rw [← hab]
    exact calcCount 16 (by decide)
  omega

end OMA.S_oeis_a224342
