import Mathlib

/-! Two finite steps in the index-three proof of the matroid basis-weight bound. -/
namespace MatroidWeightLayers

abbrev Triple := Fin 3 × Fin 3 × Fin 3

def entries (x : Triple) : List (Fin 3) := [x.1, x.2.1, x.2.2]

def homogeneous (x : Triple) : Prop := x.1 = x.2.1 ∧ x.2.1 = x.2.2
deriving Decidable

def noDuplicateAcross (x y : Triple) : Prop :=
  ∀ u : Fin 3, 2 ≤ (entries x).count u → u ∉ entries y
deriving Decidable

/-- Once repeated labels on one basis are forbidden on the other, equal
residue sums leave only two forms: constant triples or permutations. -/
theorem residue_triples : ∀ x y : Triple,
    (entries x).sum = (entries y).sum →
    noDuplicateAcross x y → noDuplicateAcross y x →
    (homogeneous x ∧ homogeneous y ∧ x.1 ≠ y.1) ∨
    ((entries x).Nodup ∧ (entries y).Nodup) := by
  decide

/-- Here p and s are the orders of the two periods, d is the size of the
partial layer, and a and b are counts after quotienting by each period. -/
theorem rank_bound {p s d a b : ℕ} (hp : 2 ≤ p) (hs : 2 ≤ s)
    (ha : p * a ≤ d) (hb : b < p) :
    p * (2+a) + s * (2+b) ≤ 2 + d + 2*p*s := by
  have hbs := Nat.mul_le_mul_left s (Nat.succ_le_of_lt hb)
  change s * (b + 1) ≤ s * p at hbs
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hs
  nlinarith [Nat.zero_le (u * v)]

end MatroidWeightLayers
