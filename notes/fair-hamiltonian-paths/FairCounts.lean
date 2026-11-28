import IntegerBalance

open Finset
open scoped BigOperators

namespace FairCayley

/-- The uniform generator vector satisfies the coset inequality for a proper
generated subgroup. Here t, d, h, n count selected generators, all generators,
subgroup elements, and group elements. -/
theorem proper_uniform_bound {t d h n : ℕ} (htd : t < d) (hth : t < h) (hn : 0 < n) :
    ((n : ℚ) - 1) * t / d ≤ n * (1 - 1 / (h : ℚ)) := by
  have hd : 0 < (d : ℚ) := by exact_mod_cast (Nat.zero_lt_of_lt htd)
  have hh : 0 < (h : ℚ) := by exact_mod_cast (Nat.zero_lt_of_lt hth)
  have htd' : (t : ℚ) + 1 ≤ d := by exact_mod_cast htd
  have hth' : (t : ℚ) + 1 ≤ h := by exact_mod_cast hth
  have hn' : 0 ≤ (n : ℚ) := by positivity
  have ht' : 0 ≤ (t : ℚ) := by positivity
  calc
    ((n : ℚ) - 1) * t / d ≤ n * t / d := by
      apply div_le_div_of_nonneg_right _ hd.le
      nlinarith
    _ ≤ n * t / ((t : ℚ)+1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) htd'
    _ = n * (1 - 1 / ((t : ℚ) + 1)) := by field_simp; ring
    _ ≤ n * (1 - 1 / (h : ℚ)) := by
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) hth') 1) hn'

/-- A sorted weight vector is maximized by a vector saturating its ordered
prefix bounds. No sign condition is needed on the weights. -/
theorem objective_le_of_prefix {c x v : ℕ → ℝ} {d : ℕ}
    (hsorted : ∀ i < d - 1, c (i+1) ≤ c i)
    (hprefix : ∀ j ≤ d, ∑ i ∈ range j, x i ≤ ∑ i ∈ range j, v i)
    (htotal : ∑ i ∈ range d, x i = ∑ i ∈ range d, v i) :
    ∑ i ∈ range d, c i * x i ≤ ∑ i ∈ range d, c i * v i := by
  have hsum := Finset.sum_range_by_parts c (fun i => v i - x i) d
  simp only [smul_eq_mul, sum_sub_distrib, ← htotal, sub_self, mul_zero, zero_sub] at hsum
  have hn : ∑ j ∈ range (d-1), (c (j+1) - c j) *
      ((∑ i ∈ range (j+1), v i) - ∑ i ∈ range (j+1), x i) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    have hit := Finset.mem_range.mp hi
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hsorted _ hit))
      (sub_nonneg.mpr (hprefix _ (by omega)))
  simp only [mul_sub, sum_sub_distrib] at hsum hn
  linarith

/-- Integer slack on every proper prefix gives a quantitative descent
certificate for the repeated-state algorithm. -/
theorem integer_prefix_descent (c u : ℕ → ℤ) (d : ℕ)
    (hsorted : ∀ i < d, c i ≤ c (i+1))
    (hprefix : ∀ j, 0 < j → j ≤ d → 1 ≤ ∑ i ∈ range j, u i)
    (htotal : ∑ i ∈ range (d+1), u i = 0) :
    ∑ i ∈ range (d+1), c i * u i ≤ c 0 - c d := by
  have hsum := Finset.sum_range_by_parts c u (d+1)
  simp only [Nat.add_sub_cancel, smul_eq_mul, htotal, mul_zero, zero_sub] at hsum
  have hp : ∑ i ∈ range d, (c (i+1) - c i) ≤
      ∑ i ∈ range d, (c (i+1) - c i) * ∑ j ∈ range (i+1), u j := by
    apply sum_le_sum
    intro i hi
    have ih := mem_range.mp hi
    exact le_mul_of_one_le_right (sub_nonneg.mpr (hsorted i ih))
      (hprefix (i+1) (by omega) (by omega))
  have htel (k : ℕ) : ∑ i ∈ range k, (c (i+1) - c i) = c k - c 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; ring
  linarith [htel d]

end FairCayley

#print axioms FairCayley.objective_le_of_prefix
namespace FairCayley

open Finset
open scoped BigOperators

def boundedSlot (d k : ℕ) : Fin (d+1) := ⟨min k d, by omega⟩

@[simp] theorem boundedSlot_val {d : ℕ} (i : Fin (d+1)) : boundedSlot d i.val = i := by
  apply Fin.ext
  exact Nat.min_eq_left (by omega)

private theorem reindexed_sum {d : ℕ} (f : Fin (d+1) → ℤ) (p : Equiv.Perm (Fin (d+1))) :
    ∑ k ∈ range (d+1), f (p (boundedSlot d k)) = ∑ i, f i := by
  rw [← Fin.sum_univ_eq_sum_range fun k => f (p (boundedSlot d k))]
  simpa using Equiv.sum_comp p f

/-- If every ordering is realized by a path whose nonempty proper prefixes
strictly overrepresent their labels, then some finite family of the actual
paths has equal total use of each label. -/
theorem fair_paths_from_orderings {Path : Type*} (d K M : ℕ)
    (counts : Path → Fin (d+1) → ℤ)
    (htotal : ∀ P, ∑ i, counts P i = K)
    (hbound : ∀ P i, |((d : ℤ)+1) * counts P i - K| ≤ M)
    (hpaths : ∀ σ : Equiv.Perm (Fin (d+1)), ∃ P : Path, ∀ t, 0 < t → t ≤ d →
      1 ≤ ∑ k ∈ range t, (((d : ℤ)+1)*counts P (σ (boundedSlot d k)) - K)) :
    ∃ l : ℕ, 0 < l ∧ ∃ paths : ℕ → Path, ∀ i j,
      ∑ k ∈ range l, counts (paths k) i = ∑ k ∈ range l, counts (paths k) j := by
  classical
  choose choosePath hprefix using hpaths
  let pick (z : Fin (d+1) → ℤ) := choosePath (Tuple.sort z)
  let F (z : Fin (d+1) → ℤ) := counts (pick z)
  let U (z : Fin (d+1) → ℤ) (i : Fin (d+1)) := ((d : ℤ)+1)*F z i - K
  have hsum (z : Fin (d+1) → ℤ) : ∑ i, U z i = 0 := by
    simp only [U,F,sum_sub_distrib,← Finset.mul_sum,htotal,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,sub_self]
  have hdec (z : Fin (d+1) → ℤ) (hz : ∑ i, z i = 0) (j : Fin (d+1)) :
      dot z (U z) ≤ -|z j| := by
    let σ := Tuple.sort z
    let c (k : ℕ) := z (σ (boundedSlot d k))
    let u (k : ℕ) := U z (σ (boundedSlot d k))
    have hs (i : ℕ) (_hi : i < d) : c i ≤ c (i+1) :=
      Tuple.monotone_sort z (show boundedSlot d i ≤ boundedSlot d (i+1) from
        (min_le_min_right _ (by omega : i ≤ i+1)))
    have hp : ∀ t, 0 < t → t ≤ d → 1 ≤ ∑ i ∈ range t, u i := hprefix σ
    have hu : ∑ i ∈ range (d+1), u i = 0 := (reindexed_sum (U z) σ).trans (hsum z)
    have hdot : (∑ i ∈ range (d+1), c i*u i) = dot z (U z) :=
      reindexed_sum (fun i => z i * U z i) σ
    have hcost := integer_prefix_descent c u d hs hp hu
    rw [hdot] at hcost
    have hlo (i : Fin (d+1)) : c 0 ≤ z i := by
      obtain ⟨k,rfl⟩ := σ.surjective i
      exact Tuple.monotone_sort z (show boundedSlot d 0 ≤ k from by
        change min 0 d ≤ k.val; simp)
    have hhi (i : Fin (d+1)) : z i ≤ c d := by
      obtain ⟨k,rfl⟩ := σ.surjective i
      exact Tuple.monotone_sort z (show k ≤ boundedSlot d d from by
        change k.val ≤ min d d; simp; omega)
    have hl := Finset.sum_le_sum (s := (univ : Finset (Fin (d+1))))
      (fun i _ => hlo i)
    have hh := Finset.sum_le_sum (s := (univ : Finset (Fin (d+1))))
      (fun i _ => hhi i)
    simp only [hz,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
      Nat.cast_one] at hl hh
    have hd : 0 < (d : ℤ)+1 := by positivity
    have hc0 : c 0 ≤ 0 := nonpos_of_mul_nonpos_right hl hd
    have hcd : 0 ≤ c d := nonneg_of_mul_nonneg_right hh hd
    have hav : |z j| ≤ c d - c 0 := abs_le.mpr ⟨by linarith [hlo j],by linarith [hhi j]⟩
    linarith
  obtain ⟨l,hl,states,h⟩ := fair_schedule F ((d : ℤ)+1) K M (by positivity)
    (by positivity) hsum (fun z i => hbound (pick z) i) hdec
  exact ⟨l,hl,fun t => pick (states t),h⟩

end FairCayley

#print axioms FairCayley.fair_paths_from_orderings
