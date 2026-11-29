import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.Parity

namespace Granvik

def Representable (n : ℕ) : Prop :=
  ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ n = a*b + b*c + c*a

def SortedRepresentation (n : ℕ) : Prop :=
  ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ n = a*b + b*c + c*a

/-- A reduced positive form with discriminant `-4n` and nonzero middle
coefficient of absolute value `2v`. -/
def ReducedWitness (n : ℕ) : Prop :=
  ∃ A C v : ℕ, 0 < A ∧ 0 < C ∧ 0 < v ∧ 2*v ≤ A ∧ A ≤ C ∧ n + v^2 = A*C

theorem representable_iff_sorted (n : ℕ) : Representable n ↔ SortedRepresentation n := by
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hn⟩
    rcases le_total a b with hab | hba
    · rcases le_total b c with hbc | hcb
      · exact ⟨a,b,c,ha,hab,hbc,hn⟩
      · rcases le_total a c with hac | hca
        · exact ⟨a,c,b,ha,hac,hcb,by rw [hn]; ring⟩
        · exact ⟨c,a,b,hc,hca,hab,by rw [hn]; ring⟩
    · rcases le_total a c with hac | hca
      · exact ⟨b,a,c,hb,hba,hac,by rw [hn]; ring⟩
      · rcases le_total b c with hbc | hcb
        · exact ⟨b,c,a,hb,hbc,hca,by rw [hn]; ring⟩
        · exact ⟨c,b,a,hc,hcb,hba,by rw [hn]; ring⟩
  · rintro ⟨a,b,c,ha,hab,hbc,hn⟩
    exact ⟨a,b,c,ha,by omega,by omega,hn⟩

theorem sorted_iff_reduced (n : ℕ) : SortedRepresentation n ↔ ReducedWitness n := by
  constructor
  · rintro ⟨a,b,c,ha,hab,hbc,hn⟩
    exact ⟨a+b,a+c,a,by omega,by omega,ha,by omega,by omega,by rw [hn]; ring⟩
  · rintro ⟨A,C,v,_,_,hv,hr,hAC,hn⟩
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show v ≤ A by omega)
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (show v ≤ C by omega)
    exact ⟨v,b,c,hv,by omega,by omega,by nlinarith⟩

theorem representable_iff_reduced (n : ℕ) : Representable n ↔ ReducedWitness n :=
  (representable_iff_sorted n).trans (sorted_iff_reduced n)

theorem odd_representable (n : ℕ) (hn : 1 < n) (ho : Odd n) : Representable n := by
  obtain ⟨k, rfl⟩ := ho
  exact ⟨1,1,k,by decide,by decide,by omega,by ring⟩

theorem multiple_four_representable (k : ℕ) (hk : 1 < k) : Representable (4*k) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
  exact ⟨2,2,j,by decide,by decide,by omega,by ring⟩

theorem small_nonrepresentable {n : ℕ} (hn : n = 1 ∨ n = 4) : ¬ Representable n := by
  intro h
  obtain ⟨a,b,c,ha,hab,hbc,e⟩ := (representable_iff_sorted n).mp h
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  have ab := Nat.le_mul_of_pos_right a hb
  have bc := Nat.le_mul_of_pos_right b hc
  have ca := Nat.le_mul_of_pos_right c ha
  have bounds : a ≤ 2 ∧ b ≤ 2 ∧ c ≤ 2 := by omega
  obtain ⟨_, _, _⟩ := bounds
  interval_cases a <;> interval_cases b <;> interval_cases c <;> omega

theorem nonrepresentable_residue {n : ℕ} (hn : 0 < n) (h : ¬ Representable n) :
    n = 1 ∨ n = 4 ∨ n % 4 = 2 := by
  by_contra! hf
  apply h
  by_cases he : n % 2 = 1
  · exact odd_representable n (by omega) ⟨n / 2, by omega⟩
  · have eq : n = 4 * (n / 4) := by omega
    exact eq ▸ multiple_four_representable (n/4) (by omega)

end Granvik
