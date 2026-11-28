import Mathlib

open Filter Set
open scoped Topology

namespace RollerCoaster

/-- A change of direction in a list of distinct natural numbers. -/
def isTurn (a b c : ℕ) : Bool := (a < b && c < b) || (b < a && b < c)

/-- The number of internal local extrema. -/
def turns : List ℕ → ℕ
  | a :: b :: c :: rest => (if isTurn a b c then 1 else 0) + turns (b :: c :: rest)
  | _ => 0

/-- The number of maximal monotone runs for the subsequences scored by Ahmed–Snevily. -/
def runs (l : List ℕ) : ℕ := if 3 ≤ l.length then 1 + turns l else 0

/-- All choices of a subsequence, in their original order. -/
def subsequences : List ℕ → List (List ℕ)
  | [] => [[]]
  | a :: l => subsequences l ++ (subsequences l).map (a :: ·)

def score (l : List ℕ) : ℕ := ((subsequences l).map runs).sum

/-- Distinct labels encode a permutation by their relative order. -/
def values (n : ℕ) : Set ℕ := {z | ∃ l : List ℕ, l.length = n ∧ l.Nodup ∧ score l = z}

noncomputable def maximum (n : ℕ) : ℕ := sSup (values n)

private lemma runs_cons (a : ℕ) (l : List ℕ) :
    runs l ≤ runs (a :: l) ∧ runs (a :: l) ≤ runs l + 2 := by
  match l with
  | [] => simp [runs]
  | [_] => simp [runs]
  | [b,c] => simp [runs, turns]; split <;> decide
  | b :: c :: d :: l =>
    simp [runs, turns, Nat.add_comm, Nat.add_left_comm]
    split <;> omega

private lemma subs_length (l : List ℕ) : (subsequences l).length = 2 ^ l.length := by
  induction l with
  | nil => simp [subsequences]
  | cons a l ih => simp [subsequences, ih, pow_succ]; omega

private lemma sums_cons (a : ℕ) (L : List (List ℕ)) :
    (L.map runs).sum ≤ (L.map (fun l => runs (a::l))).sum ∧
    (L.map (fun l => runs (a::l))).sum ≤ (L.map runs).sum + 2 * L.length := by
  induction L with
  | nil => simp
  | cons l L ih =>
    have h := runs_cons a l
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

private lemma step (a : ℕ) (l : List ℕ) :
    2 * score l ≤ score (a :: l) ∧ score (a :: l) ≤ 2 * score l + 2 * 2^l.length := by
  have h := sums_cons a (subsequences l)
  rw [subs_length] at h
  simp [score, subsequences, List.map_map, Function.comp_def]
  omega

private lemma score_bound (l : List ℕ) : score l ≤ l.length * 2^l.length := by
  induction l with
  | nil => decide
  | cons a l ih =>
    have h := (step a l).2
    simp only [List.length_cons, pow_succ]
    nlinarith

private lemma nonempty_values (n : ℕ) : (values n).Nonempty :=
  ⟨_, List.range n, List.length_range, List.nodup_range, rfl⟩

private lemma finite_values (n : ℕ) : (values n).Finite := by
  refine (Set.finite_Iic (n * 2^n)).subset ?_
  rintro z ⟨l, rfl, _, rfl⟩
  exact score_bound l

private lemma attains (n : ℕ) : maximum n ∈ values n :=
  (nonempty_values n).csSup_mem (finite_values n)

private lemma le_max (l : List ℕ) (h : l.Nodup) : score l ≤ maximum l.length :=
  le_csSup (finite_values _).bddAbove ⟨l,rfl,h,rfl⟩

private lemma max_step (n : ℕ) :
    2 * maximum n ≤ maximum (n+1) ∧ maximum (n+1) ≤ 2 * maximum n + 2 * 2^n := by
  constructor
  · obtain ⟨l,hl,hd,hs⟩ := attains n
    let a := l.sum + 1
    have ha : a ∉ l := by
      intro h
      have : a ≤ l.sum := List.single_le_sum (fun x _ => Nat.zero_le x) a h
      dsimp [a] at this
      omega
    have hm := le_max (a::l) (List.nodup_cons.mpr ⟨ha,hd⟩)
    simpa [hl,hs] using (step a l).1.trans hm
  · obtain ⟨l,hl,hd,hs⟩ := attains (n+1)
    cases l with
    | nil => simp at hl
    | cons a l =>
      have hl' : l.length = n := by simpa using hl
      have hm := le_max l (List.nodup_cons.mp hd).2
      rw [hl'] at hm
      have h := (step a l).2
      rw [hl',hs] at h
      omega

private lemma pos_three : 0 < maximum 3 := by
  have h := le_max [0,2,1] (by decide)
  change score [0,2,1] ≤ maximum 3 at h
  have : score [0,2,1] = 2 := by decide
  omega

private noncomputable def normalized (n : ℕ) : ℝ := (maximum n : ℝ) / 2^n

private lemma normalized_step (n : ℕ) :
    normalized n ≤ normalized (n+1) ∧ normalized (n+1) ≤ normalized n + 1 := by
  have h₁ : 2 * (maximum n : ℝ) ≤ (maximum (n+1) : ℝ) := by
    exact_mod_cast (max_step n).1
  have h₂ : (maximum (n+1) : ℝ) ≤ 2 * (maximum n : ℝ) + 2 * (2 : ℝ)^n := by
    exact_mod_cast (max_step n).2
  have hp : 0 < (2:ℝ)^n := by positivity
  unfold normalized
  rw [pow_succ]
  constructor
  · rw [div_le_div_iff₀ hp (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h₁ hp.le]
  · rw [div_le_iff₀ (by positivity)]
    calc
      (maximum (n+1) : ℝ) ≤ 2 * maximum n + 2 * (2:ℝ)^n := h₂
      _ = _ := by field_simp

private lemma normalized_ratio :
    Tendsto (fun n => normalized (n+1) / normalized n) atTop (𝓝 1) := by
  have mono : Monotone normalized := monotone_nat_of_le_succ (fun n => (normalized_step n).1)
  have hp : 0 < normalized 3 := by
    unfold normalized
    exact div_pos (by exact_mod_cast pos_three) (by positivity)
  have eventually_le : ∀ᶠ n : ℕ in atTop, normalized 3 ≤ normalized n :=
    (eventually_ge_atTop 3).mono (fun _ h => mono h)
  obtain hu | ⟨c,hc⟩ := tendsto_atTop_of_monotone mono
  · have hu' : Tendsto (fun n => (normalized n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hu
    have upper : Tendsto (fun n => 1 + (normalized n)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).add hu'
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    · filter_upwards [eventually_le] with n hn
      exact (one_le_div (hp.trans_le hn)).mpr (normalized_step n).1
    · filter_upwards [eventually_le] with n hn
      rw [div_le_iff₀ (hp.trans_le hn)]
      calc
        normalized (n+1) ≤ normalized n + 1 := (normalized_step n).2
        _ = _ := by field_simp [(hp.trans_le hn).ne']
  · have hcpos : 0 < c := hp.trans_le (ge_of_tendsto hc eventually_le)
    have hh : Tendsto (fun n : ℕ => normalized (n+1) / normalized n) atTop (𝓝 (c/c)) :=
      (hc.comp (tendsto_add_atTop_nat 1)).div hc hcpos.ne'
    simpa [hcpos.ne'] using hh

/-- Ahmed and Snevily's Question 7.1. -/
theorem maximum_ratio_tendsto_two :
    Tendsto (fun n : ℕ => (maximum (n+1) : ℝ) / maximum n) atTop (𝓝 2) := by
  have h := normalized_ratio.const_mul (2:ℝ)
  simp only [mul_one] at h
  convert h using 1
  funext n
  by_cases hM : (maximum n : ℝ) = 0
  · simp [normalized, hM]
  · unfold normalized
    rw [pow_succ]
    field_simp [hM]


private lemma turns_relabel (f : ℕ → ℕ) (l : List ℕ)
    (h : ∀ a ∈ l, ∀ b ∈ l, f a < f b ↔ a < b) : turns (l.map f) = turns l := by
  match l with
  | [] | [_] | [_, _] => rfl
  | a :: b :: c :: tl =>
    have h₁ := h a (by simp) b (by simp)
    have h₂ := h c (by simp) b (by simp)
    have h₃ := h b (by simp) a (by simp)
    have h₄ := h b (by simp) c (by simp)
    have ih := turns_relabel f (b :: c :: tl) (fun i hi j hj =>
      h i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj))
    simpa [turns, isTurn, h₁,h₂,h₃,h₄] using ih

private lemma subs_map (f : ℕ → ℕ) (l : List ℕ) :
    subsequences (l.map f) = (subsequences l).map (List.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [subsequences, ih, List.map_map, Function.comp_def]

private lemma subs_subset (l : List ℕ) {v : List ℕ} (h : v ∈ subsequences l) : v ⊆ l := by
  induction l generalizing v with
  | nil => simpa [subsequences] using h
  | cons a l ih =>
    rcases List.mem_append.mp h with h | h
    · exact fun _ hx => List.mem_cons_of_mem _ (ih h hx)
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
      exact List.cons_subset_cons _ (ih hw)

private lemma score_relabel (f : ℕ → ℕ) (l : List ℕ)
    (h : ∀ a ∈ l, ∀ b ∈ l, f a < f b ↔ a < b) : score (l.map f) = score l := by
  simp only [score, subs_map, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  have hh := subs_subset l hw
  simp [runs, turns_relabel f w (fun i hi j hj => h i (hh hi) j (hh hj))]

/-- The same scores are attained by ordinary permutations of 0, ..., n-1. -/
theorem values_eq_permutation_scores (n : ℕ) :
    values n = {z | ∃ l : List ℕ, l.Perm (List.range n) ∧ score l = z} := by
  ext z
  constructor
  · rintro ⟨l,hl,hd,rfl⟩
    let s := l.toFinset
    have hc : s.card = n := (List.toFinset_card_of_nodup hd).trans hl
    let e := s.orderIsoOfFin hc
    let f (i : ℕ) := if h : i ∈ s then (e.symm ⟨i,h⟩ : Fin n).val else 0
    have hord : ∀ a ∈ l, ∀ b ∈ l, f a < f b ↔ a < b := by
      intro a ha b hb
      have ha' : a ∈ s := List.mem_toFinset.mpr ha
      have hb' : b ∈ s := List.mem_toFinset.mpr hb
      simp only [f,dif_pos ha',dif_pos hb']
      exact e.symm.lt_iff_lt
    refine ⟨l.map f, ?_, score_relabel f l hord⟩
    have hd' : (l.map f).Nodup := hd.map_on (fun a ha b hb he => by
      have hab := hord a ha b hb
      have hba := hord b hb a ha
      omega)
    apply (List.perm_ext_iff_of_nodup hd' List.nodup_range).mpr
    intro x
    rw [List.mem_range, List.mem_map]
    constructor
    · rintro ⟨a,ha,rfl⟩
      have ha' : a ∈ s := List.mem_toFinset.mpr ha
      simp only [f,dif_pos ha']
      exact Fin.isLt _
    · intro hx
      let a := e ⟨x,hx⟩
      have ha : a.val ∈ s := a.property
      refine ⟨a.val, List.mem_toFinset.mp ha, ?_⟩
      simp [f,ha,a]
  · rintro ⟨l,h,rfl⟩
    exact ⟨l,h.length_eq.trans List.length_range,h.nodup_iff.mpr List.nodup_range,rfl⟩

/-- The maximum over all permutations of the initial segment of length n. -/
noncomputable def permutationMaximum (n : ℕ) : ℕ :=
  sSup {z : ℕ | ∃ l : List ℕ, l.Perm (List.range n) ∧ score l = z}

/-- Question 7.1 in terms of the maximum over literal permutations. -/
theorem permutationMaximum_ratio_tendsto_two :
    Tendsto (fun n : ℕ => (permutationMaximum (n+1) : ℝ) / permutationMaximum n)
      atTop (𝓝 2) := by
  simpa only [maximum, values_eq_permutation_scores, permutationMaximum] using
    maximum_ratio_tendsto_two

#print axioms maximum_ratio_tendsto_two
#print axioms permutationMaximum_ratio_tendsto_two

end RollerCoaster
