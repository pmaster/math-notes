import Mathlib

open scoped BigOperators
open Finset

namespace FairCayley

variable {I : Type*} [Fintype I]

def energy (z : I → ℤ) : ℤ := ∑ i, z i ^ 2

def dot (z w : I → ℤ) : ℤ := ∑ i, z i * w i

theorem energy_add (z w : I → ℤ) :
    energy (z+w) = energy z + 2 * dot z w + energy w := by
  simp only [energy, dot, Pi.add_apply, add_sq, Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  simp only [mul_assoc]

theorem energy_le_card_mul {z : I → ℤ} {M : ℤ} (h : ∀ i, |z i| ≤ M) :
    energy z ≤ (Fintype.card I : ℤ) * M ^ 2 := by
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) (g := fun _ : I => M^2) ?_)
  · simp
  · intro i _
    have hi := h i
    have ha := abs_nonneg (z i)
    nlinarith [sq_abs (z i), mul_nonneg (sub_nonneg.mpr hi) (by omega : 0 ≤ M + |z i|)]

/-- Bounded integer increments and a descent choice at each balanced state
force an exact repetition. The increment may depend on the whole state. -/
theorem integer_balance_repeats (z : ℕ → I → ℤ) (w : ℕ → I → ℤ) (M : ℤ)
    (_hM : 0 ≤ M) (hz : z 0 = 0) (hnext : ∀ t, z (t+1) = z t + w t)
    (hbound : ∀ t i, |w t i| ≤ M)
    (hdec : ∀ t i, dot (z t) (w t) ≤ -|z t i|) :
    ∃ a b : ℕ, a < b ∧ z a = z b := by
  classical
  let d : ℤ := Fintype.card I
  let B := d * M^2
  let T := d * (B+M)^2
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have henergy (t : ℕ) : energy (z t) ≤ T := by
    induction t with
    | zero => simpa [hz,energy] using hT
    | succ t ih =>
      by_cases hbig : ∃ i, B ≤ |z t i|
      · obtain ⟨i,hi⟩ := hbig
        have hw : energy (w t) ≤ B := energy_le_card_mul (hbound t)
        rw [hnext, energy_add]
        linarith [hdec t i]
      · apply energy_le_card_mul
        intro i
        rw [hnext,Pi.add_apply]
        exact (abs_add_le ..).trans <| add_le_add
          (le_of_lt (lt_of_not_ge (fun hi => hbig ⟨i,hi⟩))) (hbound t i)
  have hc (t : ℕ) (i : I) : |z t i| ≤ T+1 := by
    have hzi : z t i ^ 2 ≤ energy (z t) :=
      Finset.single_le_sum (fun j _ => sq_nonneg (z t j)) (Finset.mem_univ i)
    have he := henergy t
    have h1 : |z t i| ≤ z t i ^ 2 + 1 := by nlinarith [sq_abs (z t i), sq_nonneg (|z t i| - 1)]
    omega
  let code (t : ℕ) : I → Set.Icc (-(T+1)) (T+1) := fun i =>
    ⟨z t i, abs_le.mp (hc t i)⟩
  obtain ⟨a,b,hab,heq⟩ := Finite.exists_ne_map_eq_of_infinite code
  have heq' : z a = z b := funext fun i => congrArg Subtype.val (congrFun heq i)
  rcases lt_or_gt_of_ne hab with h|h
  · exact ⟨a,b,h,heq'⟩
  · exact ⟨b,a,h,heq'.symm⟩

/-- From a bounded scheduling choice with the indicated descent property,
produce a nonempty finite sequence of its actual outputs. Every label has
the same total count over this sequence. -/
theorem fair_schedule (F : (I → ℤ) → I → ℤ) (d K M : ℤ) (hd : 0 < d) (hM : 0 ≤ M)
    (hsum : ∀ z, ∑ i, (d * F z i - K) = 0)
    (hbound : ∀ z i, |d * F z i - K| ≤ M)
    (hdec : ∀ z : I → ℤ, ∑ i, z i = 0 → ∀ i, dot z (fun j => d * F z j - K) ≤ -|z i|) :
    ∃ l : ℕ, 0 < l ∧ ∃ states : ℕ → I → ℤ,
      ∀ i j : I, ∑ k ∈ range l, F (states k) i = ∑ k ∈ range l, F (states k) j := by
  let U (q : I → ℤ) (i : I) := d * F q i - K
  let z : ℕ → I → ℤ := Nat.rec 0 (fun _ q => q + U q)
  have hnext (t : ℕ) : z (t+1) = z t + U (z t) := rfl
  have hz (t : ℕ) : ∑ i, z t i = 0 := by
    induction t with
    | zero => simp [z]
    | succ t ih => simpa only [hnext, Pi.add_apply, sum_add_distrib, ih, zero_add] using hsum (z t)
  obtain ⟨a,b,hab,heq⟩ := integer_balance_repeats z (fun t => U (z t)) M hM rfl
    hnext (fun t => hbound (z t)) (fun t => hdec (z t) (hz t))
  have htel (l : ℕ) (i : I) :
      z (a+l) i - z a i = d * ∑ k ∈ range l, F (z (a+k)) i - l * K := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.add_succ, hnext, Pi.add_apply, sum_range_succ, Nat.cast_succ]
      dsimp [U]
      linarith only [ih, mul_add d (∑ k ∈ range l, F (z (a+k)) i) (F (z (a+l)) i),
        add_mul (l : ℤ) 1 K, one_mul K]
  refine ⟨b-a, by omega, fun k => z (a+k), ?_⟩
  intro i j
  have hi := htel (b-a) i
  have hj := htel (b-a) j
  rw [show a + (b-a) = b by omega, ← heq, sub_self] at hi hj
  exact mul_left_cancel₀ (ne_of_gt hd) (by linarith only [hi,hj])

end FairCayley

#print axioms FairCayley.integer_balance_repeats
#print axioms FairCayley.fair_schedule
