import Mathlib

/-! The residual matching cutoff for a finite bipartite comparability board.
The two finite types can be empty. An edge is a cell where the given relation holds. -/

namespace StrongTableaux.HeightTwo

open Set

variable {L R : Type*} {B : L → R → Prop}

/-- A labeled matching. The two embeddings enforce disjointness of endpoints. -/
structure Matching (B : L → R → Prop) (k : ℕ) where
  row : Fin k ↪ L
  col : Fin k ↪ R
  edge : ∀ i, B (row i) (col i)

def Mixed (B : L → R → Prop) : Prop :=
  (∃ a b, B a b) ∧ ∃ a b, ¬ B a b

/-- Three vertices with exactly one comparability in the associated height-two poset.
The third vertex lies in the side of either endpoint of the comparable pair. -/
def HasTwoPlusOne (B : L → R → Prop) : Prop :=
  (∃ a b d, B a b ∧ ¬ B a d) ∨ (∃ b a c, B a b ∧ ¬ B c b)

theorem mixed_iff_twoPlusOne : Mixed B ↔ HasTwoPlusOne B := by
  classical
  constructor
  · rintro ⟨⟨a, b, he⟩, ⟨c, d, hz⟩⟩
    by_cases h : B a d
    · exact Or.inr ⟨d, a, c, h, hz⟩
    · exact Or.inl ⟨a, b, d, he, h⟩
  · rintro (⟨a, b, d, he, hz⟩ | ⟨b, a, c, he, hz⟩)
    · exact ⟨⟨a, b, he⟩, ⟨a, d, hz⟩⟩
    · exact ⟨⟨a, b, he⟩, ⟨c, b, hz⟩⟩

def Matching.free {k : ℕ} (M : Matching B k) (a : L) (b : R) : Prop :=
  a ∉ range M.row ∧ b ∉ range M.col

/-- Deleting the endpoints of this many matched edges leaves a filled and an empty cell. -/
def MixedAfter (B : L → R → Prop) (j : ℕ) : Prop :=
  ∃ M : Matching B j,
    (∃ a b, M.free a b ∧ B a b) ∧ (∃ a b, M.free a b ∧ ¬ B a b)

private def flip (M : Matching B k) : Matching (fun b a ↦ B a b) k :=
  ⟨M.col, M.row, M.edge⟩

private theorem flip_after (h : MixedAfter (fun b a ↦ B a b) j) : MixedAfter B j := by
  obtain ⟨M, ⟨b, a, ⟨hb, ha⟩, he⟩, ⟨d, c, ⟨hd, hc⟩, hz⟩⟩ := h
  exact ⟨flip M, ⟨a, b, ⟨ha, hb⟩, he⟩, ⟨c, d, ⟨hc, hd⟩, hz⟩⟩

private def shorten (M : Matching B k) {t : ℕ} (h : t ≤ k) : Matching B t :=
  ⟨(Fin.castLEEmb h).trans M.row, (Fin.castLEEmb h).trans M.col,
    fun i ↦ M.edge (Fin.castLE h i)⟩

private def drop (M : Matching B (j+1)) (p : Fin (j+1)) : Matching B j :=
  ⟨p.succAboveEmb.trans M.row, p.succAboveEmb.trans M.col, fun i ↦ M.edge (p.succAbove i)⟩

private lemma dropped_free {X : Type*} (f : Fin (j+1) ↪ X) (p : Fin (j+1)) :
    f p ∉ range (p.succAboveEmb.trans f) := by
  rintro ⟨i, hi⟩
  exact Fin.succAbove_ne p i (f.injective hi)

private lemma remains_free {X : Type*} (f : Fin (j+1) ↪ X) (p : Fin (j+1)) {a : X}
    (h : a ∉ range f) : a ∉ range (p.succAboveEmb.trans f) := by
  rintro ⟨i, hi⟩
  exact h ⟨p.succAbove i, hi⟩

private def add (M : Matching B k) {a b} (hf : M.free a b) (he : B a b) :
    Matching B (k+1) where
  row := Fin.Embedding.cons M.row hf.1
  col := Fin.Embedding.cons M.col hf.2
  edge := by
    intro i
    cases i using Fin.cases with
    | zero => exact he
    | succ t => exact M.edge t

/-- A hole in a free row can be protected by omitting at most one existing edge. -/
private theorem free_hole (M : Matching B (j+1)) {x b}
    (hx : x ∉ range M.row) (hz : ¬ B x b) : MixedAfter B j := by
  classical
  by_cases hc : b ∈ range M.col
  · obtain ⟨p, rfl⟩ := hc
    exact ⟨drop M p,
      ⟨M.row p, M.col p, ⟨dropped_free M.row p, dropped_free M.col p⟩, M.edge p⟩,
      ⟨x, M.col p, ⟨remains_free M.row p hx, dropped_free M.col p⟩, hz⟩⟩
  · let p : Fin (j+1) := 0
    exact ⟨drop M p,
      ⟨M.row p, M.col p, ⟨dropped_free M.row p, dropped_free M.col p⟩, M.edge p⟩,
      ⟨x, b, ⟨remains_free M.row p hx, remains_free M.col p hc⟩, hz⟩⟩

/-- One free row and any hole suffice. An exchange frees the row of the hole if needed. -/
private theorem free_row (M : Matching B (j+1)) {x : L} (hx : x ∉ range M.row)
    {a : L} {b : R} (hz : ¬ B a b) : MixedAfter B j := by
  classical
  by_cases ha : a ∈ range M.row
  · obtain ⟨p, rfl⟩ := ha
    by_cases he : B x (M.col p)
    · let N := add (drop M p) (a := x) (b := M.col p)
          ⟨remains_free M.row p hx, dropped_free M.col p⟩ he
      apply free_hole N (x := M.row p) (b := b) _ hz
      rintro ⟨i, hi⟩
      cases i using Fin.cases with
      | zero => exact hx ⟨p, hi.symm⟩
      | succ i => exact dropped_free M.row p ⟨i, hi⟩
    · exact free_hole M hx he
  · exact free_hole M ha hz

private lemma exists_free {X : Type*} [Fintype X] (f : Fin k ↪ X)
    (h : k < Fintype.card X) : ∃ x, x ∉ range f := by
  classical
  by_contra! hall
  have hc := Fintype.card_le_of_surjective f hall
  simp only [Fintype.card_fin] at hc
  omega

private lemma size_le {X : Type*} [Fintype X] (f : Fin k ↪ X) : k ≤ Fintype.card X := by
  simpa using Fintype.card_le_of_injective f f.injective

private lemma two_free {X : Type*} [Fintype X] (f : Fin k ↪ X) {a c : X}
    (ha : a ∉ range f) (hc : c ∉ range f) (hne : a ≠ c) :
    k+2 ≤ Fintype.card X := by
  have hf : c ∉ range (Fin.Embedding.cons f ha) := by
    rintro ⟨i, hi⟩
    cases i using Fin.cases with
    | zero => exact hne hi
    | succ i => exact hc ⟨i, hi⟩
  exact size_le (Fin.Embedding.cons (Fin.Embedding.cons f ha) hf)

variable [Fintype L]

noncomputable def matchingNumber (B : L → R → Prop) : ℕ := by
  classical
  exact Nat.findGreatest (fun k ↦ Nonempty (Matching B k)) (Fintype.card L)

theorem matching_iff_le (k : ℕ) : Nonempty (Matching B k) ↔ k ≤ matchingNumber B := by
  classical
  constructor
  · rintro ⟨M⟩
    exact Nat.le_findGreatest (size_le M.row) ⟨M⟩
  · intro h
    have hempty : Nonempty (Matching B 0) :=
      ⟨⟨⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩, ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩,
        fun i ↦ Fin.elim0 i⟩⟩
    obtain ⟨M⟩ : Nonempty (Matching B (matchingNumber B)) :=
      Nat.findGreatest_spec (P := fun t ↦ Nonempty (Matching B t))
        (Nat.zero_le (Fintype.card L)) hempty
    exact ⟨shorten M h⟩

variable [Fintype R]

/-- The sharp cutoff for a size-j matching whose residual board is mixed. -/
theorem mixedAfter_iff (j : ℕ) :
    MixedAfter B j ↔
      Mixed B ∧ j < matchingNumber B ∧ 2*j + 3 ≤ Fintype.card L + Fintype.card R := by
  classical
  constructor
  · rintro ⟨M, ⟨a, b, hab, he⟩, ⟨c, d, hcd, hz⟩⟩
    refine ⟨⟨⟨a, b, he⟩, ⟨c, d, hz⟩⟩, (matching_iff_le (B := B) (j+1)).mp
      ⟨add M hab he⟩, ?_⟩
    by_cases h : a = c
    · subst c
      have hbd : b ≠ d := by rintro rfl; exact hz he
      have hc := two_free M.col hab.2 hcd.2 hbd
      have hr := size_le (Fin.Embedding.cons M.row hab.1)
      omega
    · have hr := two_free M.row hab.1 hcd.1 h
      have hc := size_le (Fin.Embedding.cons M.col hab.2)
      omega
  · rintro ⟨⟨_, a, b, hz⟩, hsize, hn⟩
    obtain ⟨M⟩ := (matching_iff_le (B := B) (j+1)).mpr hsize
    by_cases hl : j+1 < Fintype.card L
    · obtain ⟨x, hx⟩ := exists_free M.row hl
      exact free_row M hx hz
    · have hr : j+1 < Fintype.card R := by omega
      obtain ⟨x, hx⟩ := exists_free M.col hr
      exact flip_after (free_row (flip M) hx hz)

theorem mixedAfter_iff_twoPlusOne (j : ℕ) :
    MixedAfter B j ↔
      HasTwoPlusOne B ∧ j < matchingNumber B ∧ 2*j + 3 ≤ Fintype.card L + Fintype.card R := by
  rw [mixedAfter_iff, mixed_iff_twoPlusOne]

#print axioms mixedAfter_iff_twoPlusOne

end StrongTableaux.HeightTwo
