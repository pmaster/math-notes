import Mathlib

namespace CapEight

def pairs (n : ℕ) := n * (n - 1) / 2

def triples (n : ℕ) := n * (n - 1) * (n - 2) / 6

def central (a b c : ℕ) :=
  if a % 3 = b % 3 then c else if a % 3 = c % 3 then b else a

def inequality (a b c : ℕ) : Prop :=
  17 * central a b c + 728 * (pairs a + pairs b + pairs c) ≤
    46064424 + 3 * (triples a + triples b + triples c)

instance (a b c : ℕ) : Decidable (inequality a b c) := by unfold inequality; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private theorem table : ∀ i : Fin 67, ∀ j : Fin 34,
    let a := i.val + 188
    let c := j.val + 255
    let b := 764 - a - c
    a ≤ b → b ≤ c → inequality a b c := by decide +kernel

theorem profile_inequality (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c)
    (hm : c ≤ 288) (hs : a + b + c = 764) : inequality a b c := by
  let i : Fin 67 := ⟨a - 188, by omega⟩
  let j : Fin 34 := ⟨c - 255, by omega⟩
  have hi : i.val + 188 = a := by dsimp [i]; omega
  have hj : j.val + 255 = c := by dsimp [j]; omega
  have hb : 764 - a - c = b := by omega
  have h := table i j
  dsimp only at h
  rw [hi, hj, hb] at h
  exact h hab hbc

theorem incompatible_totals (s : ℕ) (lower : 764 * 1093 ≤ s)
    (upper : 17 * s + 728 * 318572338 ≤ 46064424 * 3280 + 3 * 26947780496) : False := by
  omega

#print axioms profile_inequality
#print axioms incompatible_totals

end CapEight
