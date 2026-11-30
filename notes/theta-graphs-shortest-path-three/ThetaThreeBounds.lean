import Mathlib

/-! The normalized group sums for the Chen–He–Wang expansion of theta(a,b,3).
The interval of length x starts with a remainder u and ends with a piece t.
The list ys consists of the entire parts strictly between these two pieces. -/
namespace Theta3Groups

def ratio (x : ℕ) : ℚ := (x : ℚ) / (x-1)

def pairs : List ℕ → ℚ
  | [] => 0
  | y :: ys => (y : ℚ) * (ys.sum : ℚ) + pairs ys

def predecessor (y previous v s : ℕ) : ℚ :=
  ratio y * ((if s = 1 then (y : ℚ)-5 else ((s : ℚ)-2)*v-6) +
      (if y = 2 then (previous : ℚ) else 0))

def predecessors (v previous t : ℕ) : List ℕ → ℚ
  | [] => 0
  | y :: ys =>
    predecessor y previous v (ys.sum+t) + predecessors (v+y) y t ys

def donor (u s next t : ℕ) (ys : List ℕ) : ℚ :=
  let x := u + ys.sum + t
  2*(x : ℚ)-5 + (if x = 2 then (next : ℚ) else 0)
    - u - (if s = 1 then 0 else (u : ℚ)+1) +
    (u : ℚ) * ((ys.sum : ℚ)+t) + pairs ys + (t : ℚ)*ys.sum

def transfer (u : ℕ) : ℚ :=
  if u = 1 then 2 else if u = 2 then 3 else if u = 3 then 4/3 else 0

def charge (u s x : ℕ) : ℚ :=
  if s = 1 ∧ u+2 ≤ x then transfer u else 0

def normalized (u s next t : ℕ) (ys : List ℕ) : ℚ :=
  ratio (u+ys.sum+t) * donor u s next t ys + predecessors u (s+u) t ys

private theorem one_le_ratio (x : ℕ) (hx : 2 ≤ x) : 1 ≤ ratio x := by
  have h : (2 : ℚ) ≤ x := by exact_mod_cast hx
  unfold ratio
  apply (le_div_iff₀ (by linarith : 0 < (x : ℚ)-1)).2
  linarith

private theorem ratio_le (x : ℕ) (hx : 3 ≤ x) : ratio x ≤ 3/2 := by
  have h : (3 : ℚ) ≤ x := by exact_mod_cast hx
  unfold ratio
  apply (div_le_iff₀ (by linarith : 0 < (x : ℚ)-1)).2
  linarith

theorem charge_bound (u s x : ℕ) : charge u s x ≤ 3*(u : ℚ) := by
  unfold charge transfer
  split_ifs <;> subst_vars <;> norm_num

private theorem pred_two (z v s : ℕ) (hz : 2 ≤ z) (hs : 1 ≤ s) :
    -8 ≤ predecessor 2 z v s := by
  unfold predecessor ratio
  norm_num
  split_ifs with h
  · have hz' : (2 : ℚ) ≤ z := by exact_mod_cast hz
    linarith
  · have h2 : (2 : ℚ) ≤ s := by exact_mod_cast (by omega : 2 ≤ s)
    have hz' : (2 : ℚ) ≤ z := by exact_mod_cast hz
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (Nat.cast_nonneg (α:=ℚ) v)]

private theorem pred_bound (y z v s : ℕ) (hy : 2 ≤ y) (hz : 2 ≤ z) (hs : 1 ≤ s) :
    -9 ≤ predecessor y z v s := by
  by_cases h2 : y = 2
  · subst y
    linarith [pred_two z v s hz hs]
  have h3 : 3 ≤ y := by omega
  have h3' : (3:ℚ) ≤ y := by exact_mod_cast h3
  have hr := ratio_le y h3
  have hn : 0 ≤ ratio y := by linarith [one_le_ratio y hy]
  unfold predecessor
  simp only [if_neg h2, add_zero]
  have hf : (-6:ℚ) ≤ (if s=1 then (y:ℚ)-5 else ((s:ℚ)-2)*v-6) := by
    split_ifs with h
    · linarith
    · have h2s : (2 : ℚ) ≤ s := by exact_mod_cast (by omega : 2 ≤ s)
      nlinarith [mul_nonneg (sub_nonneg.mpr h2s) (Nat.cast_nonneg (α:=ℚ) v)]
  nlinarith [mul_le_mul_of_nonneg_left hf hn]

private theorem pred_last_two (z v : ℕ) (hz : 2 ≤ z) : -2 ≤ predecessor 2 z v 1 := by
  have hz' : (2 : ℚ) ≤ z := by exact_mod_cast hz
  norm_num [predecessor, ratio]
  linarith

private theorem pred_last (y z v : ℕ) (hy : 2 ≤ y) (hz : 2 ≤ z) :
    -3 ≤ predecessor y z v 1 := by
  by_cases h2 : y = 2
  · subst y
    linarith [pred_last_two z v hz]
  have h3 : 3 ≤ y := by omega
  have h3' : (3:ℚ) ≤ y := by exact_mod_cast h3
  have hr := ratio_le y h3
  have hn : 0 ≤ ratio y := by linarith [one_le_ratio y hy]
  simp [predecessor,h2]
  nlinarith [mul_nonneg hn (show 0 ≤ (y:ℚ)-3 by linarith)]

private theorem bulk (ys : List ℕ) (hy : ∀ y ∈ ys, 2 ≤ y) :
    2*(ys.length:ℚ) ≤ ys.sum ∧
    2*(ys.length:ℚ)*((ys.length:ℚ)-1) ≤ pairs ys := by
  induction ys with
  | nil => norm_num [pairs]
  | cons y ys ih =>
    obtain ⟨hs,hp⟩ := ih (fun z hz => hy z (List.mem_cons_of_mem _ hz))
    have hy' : (2:ℚ) ≤ y := by exact_mod_cast hy y (List.mem_cons_self ..)
    simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one, pairs]
    constructor
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr hy') (Nat.cast_nonneg (α:=ℚ) ys.sum)]

private theorem predecessors_bound (ys : List ℕ) (v z t : ℕ)
    (hy : ∀ y ∈ ys, 2 ≤ y) (hz : 2 ≤ z) (ht : 1 ≤ t) :
    -9*(ys.length:ℚ) + (if t=1 ∧ ys ≠ [] then 6 else 0) ≤ predecessors v z t ys := by
  induction ys generalizing v z with
  | nil => norm_num [predecessors]
  | cons y ys ih =>
    have hy1 := hy y (List.mem_cons_self ..)
    have hy2 := fun a (ha : a ∈ ys) => hy a (List.mem_cons_of_mem _ ha)
    have hrec := ih (v+y) y hy2 hy1
    simp only [predecessors, List.length_cons, Nat.cast_add, Nat.cast_one,
      ne_eq, List.cons_ne_nil, not_false_eq_true, and_true]
    by_cases h : ys = []
    · subst ys
      simp only [List.sum_nil, List.length_nil, Nat.cast_zero, zero_add, predecessors, add_zero]
      by_cases ht1 : t = 1
      · subst t
        norm_num
        exact pred_last y z v hy1 hz
      · simp only [if_neg ht1]
        linarith [pred_bound y z v t hy1 hz ht]
    · have hp := pred_bound y z v (ys.sum+t) hy1 hz (by omega)
      by_cases ht1 : t = 1 <;> simp [ht1,h] at hrec hp ⊢ <;> linarith

def lower (u t : ℕ) (ys : List ℕ) : ℚ :=
  2*((ys.sum:ℚ)+t)-6 + (u:ℚ)*((ys.sum:ℚ)+t) + pairs ys + (t:ℚ)*ys.sum

private theorem lower_le (u s next t : ℕ) (ys : List ℕ) :
    lower u t ys ≤ donor u s next t ys := by
  unfold lower donor
  have hn := Nat.cast_nonneg (α:=ℚ) next
  have hu := Nat.cast_nonneg (α:=ℚ) u
  dsimp only
  split_ifs <;> simp only [Nat.cast_add] <;> linarith

private theorem scaled_lower (u s next t : ℕ) (ys : List ℕ)
    (hx : 2 ≤ u+ys.sum+t) (M : ℚ) (hm : 0 ≤ M) (hl : M ≤ lower u t ys) :
    M ≤ ratio (u+ys.sum+t)*donor u s next t ys := by
  have hd := hl.trans (lower_le u s next t ys)
  have hr := one_le_ratio _ hx
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (hm.trans hd)]

private theorem many_groups (u s next t : ℕ) (ys : List ℕ)
    (hy : ∀ y ∈ ys, 2 ≤ y) (hz : 2 ≤ s+u) (ht : 1 ≤ t) (hk : 2 ≤ ys.length) :
    3*(u:ℚ) ≤ normalized u s next t ys := by
  obtain ⟨hs,hp⟩ := bulk ys hy
  have hk' : (2:ℚ) ≤ ys.length := by exact_mod_cast hk
  have hu := Nat.cast_nonneg (α:=ℚ) u
  have hsum : 4 ≤ ys.sum := by exact_mod_cast (show (4:ℚ) ≤ ys.sum by linarith)
  have hx : 2 ≤ u+ys.sum+t := by omega
  have hyne : ys ≠ [] := by intro h; simp [h] at hk
  have hpterm := predecessors_bound ys u (s+u) t hy hz ht
  unfold normalized
  by_cases h1 : t=1
  · subst t
    simp [hyne] at hpterm
    have hm : 0 ≤ 9*(ys.length:ℚ)-6+3*u := by linarith
    have hlo : 9*(ys.length:ℚ)-6+3*u ≤ lower u 1 ys := by
      unfold lower
      simp only [Nat.cast_one]
      nlinarith [mul_nonneg (show 0 ≤ 2*(ys.length:ℚ)-1 by linarith)
        (sub_nonneg.mpr hk'), mul_nonneg hu (show 0 ≤ (ys.sum:ℚ)-2 by linarith)]
    linarith [scaled_lower u s next 1 ys hx _ hm hlo]
  · simp [h1] at hpterm
    have ht' : (2:ℚ) ≤ t := by exact_mod_cast (by omega : 2 ≤ t)
    have hm : 0 ≤ 9*(ys.length:ℚ)+3*u := by positivity
    have hlo : 9*(ys.length:ℚ)+3*u ≤ lower u t ys := by
      unfold lower
      nlinarith [mul_nonneg (show 0 ≤ 2*(ys.length:ℚ)+1 by linarith)
        (sub_nonneg.mpr hk'), mul_nonneg hu (show 0 ≤ (ys.sum:ℚ)+t-3 by linarith),
        mul_nonneg (sub_nonneg.mpr ht') (Nat.cast_nonneg (α:=ℚ) ys.sum)]
    linarith [scaled_lower u s next t ys hx _ hm hlo]

private theorem one_lower (u y t a b : ℕ) (hy : a ≤ y) (ht : b ≤ t) :
    2*((a:ℚ)+b)-6 + (a:ℚ)*b + (u:ℚ)*((a:ℚ)+b) ≤ lower u t [y] := by
  have h1 : (a:ℚ) ≤ y := by exact_mod_cast hy
  have h2 : (b:ℚ) ≤ t := by exact_mod_cast ht
  simp [lower,pairs]
  nlinarith [mul_le_mul h1 h2 (Nat.cast_nonneg (α:=ℚ) b) (Nat.cast_nonneg (α:=ℚ) y),
    mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Nat.cast_nonneg (α:=ℚ) u)]

private theorem one_group (u s next y t : ℕ)
    (hy : 2 ≤ y) (hz : 2 ≤ s+u) (ht : 1 ≤ t) :
    3*(u:ℚ) ≤ normalized u s next t [y] := by
  have hu := Nat.cast_nonneg (α:=ℚ) u
  have hx : 2 ≤ u+[y].sum+t := by simp; omega
  have pay (M C : ℚ) (hm : 0 ≤ M) (hl : M ≤ lower u t [y])
      (hc : -C ≤ predecessor y (s+u) u t) (hpay : 3*(u:ℚ)+C ≤ M) :
      3*(u:ℚ) ≤ normalized u s next t [y] := by
    have hd := scaled_lower u s next t [y] hx M hm hl
    unfold normalized
    simp only [predecessors, List.sum_nil, zero_add, add_zero]
    linarith
  by_cases h2 : y=2
  · subst y
    by_cases h1 : t=1
    · subst t
      have hl := one_lower u 2 1 2 1 (by rfl) (by rfl)
      norm_num at hl
      exact pay (2+3*u) 2 (by positivity) (by linarith)
        (pred_last_two _ _ hz) (by linarith)
    by_cases ht2 : t=2
    · subst t
      have hl := one_lower u 2 2 2 2 (by rfl) (by rfl)
      norm_num at hl
      have hd : 6+4*(u:ℚ) ≤ donor u s next 2 [2] :=
        (show 6+4*(u:ℚ) ≤ lower u 2 [2] by linarith).trans (lower_le ..)
      have hr := one_le_ratio (u+4) (by omega)
      have hr' : 8+3*(u:ℚ) ≤ ratio (u+4) * (6+4*(u:ℚ)) := by
        unfold ratio
        rw [div_mul_eq_mul_div, le_div_iff₀ (by push_cast; linarith)]
        push_cast
        nlinarith [mul_nonneg hu (show 0 ≤ (u:ℚ)+5 by linarith)]
      have hm := mul_le_mul_of_nonneg_left hd (show 0 ≤ ratio (u+4) by linarith)
      have hp := pred_two (s+u) u 2 hz (by decide)
      unfold normalized
      simp only [predecessors,List.sum_nil,List.sum_cons,zero_add,add_zero]
      rw [show u+2+2=u+4 by omega]
      linarith
    have ht3 : 3 ≤ t := by omega
    have hl := one_lower u 2 t 2 3 (by rfl) ht3
    norm_num at hl
    exact pay (10+5*u) 8 (by positivity) (by linarith)
      (pred_two _ _ _ hz ht) (by linarith)
  · have hy3 : 3 ≤ y := by omega
    by_cases h1 : t=1
    · subst t
      have hl := one_lower u y 1 3 1 hy3 (by rfl)
      norm_num at hl
      exact pay (5+4*u) 3 (by positivity) (by linarith)
        (pred_last _ _ _ hy hz) (by linarith)
    · have ht2 : 2 ≤ t := by omega
      have hl := one_lower u y t 3 2 hy3 ht2
      norm_num at hl
      exact pay (10+5*u) 9 (by positivity) (by linarith)
        (pred_bound _ _ _ _ hy hz ht) (by linarith)

/-- Every group with at least one whole intervening part pays the larger
charge 3u, including the possible transfer from a group with no whole parts. -/
theorem nonempty_groups (u s next t : ℕ) (ys : List ℕ)
    (hy : ∀ y ∈ ys, 2 ≤ y) (hz : 2 ≤ s+u) (ht : 1 ≤ t) (hne : ys ≠ []) :
    3*(u:ℚ) ≤ normalized u s next t ys := by
  match ys with
  | [] => contradiction
  | [y] => exact one_group u s next y t (hy y (by simp)) hz ht
  | y::z::tail => exact many_groups u s next t _ hy hz ht (by simp)

private theorem empty_first (u next t : ℕ) :
    donor u 1 next t [] = 2*((u:ℚ)+t)-5 +
      (if u+t=2 then (next:ℚ) else 0) + (u:ℚ)*(t-1) := by
  simp [donor,pairs]
  ring

private theorem empty_later (u s next t : ℕ) (hs : s ≠ 1) :
    donor u s next t [] = (t:ℚ)*(u+2)-6 +
      (if u+t=2 then (next:ℚ) else 0) := by
  simp [donor,pairs,hs]
  ring

private theorem empty_first_nonneg (u next t : ℕ)
    (ht : 1 ≤ t) (hx : 2 ≤ u+t) (hn : 2 ≤ next) : 0 ≤ donor u 1 next t [] := by
  rw [empty_first]
  have ht' : (1:ℚ) ≤ t := by exact_mod_cast ht
  have hn' : (2:ℚ) ≤ next := by exact_mod_cast hn
  have hprod := mul_nonneg (Nat.cast_nonneg (α:=ℚ) u) (sub_nonneg.mpr ht')
  split_ifs with h
  · have hi : (u:ℚ)+t=2 := by exact_mod_cast h
    linarith
  · have hi : (3:ℚ) ≤ (u:ℚ)+t := by exact_mod_cast (by omega : 3 ≤ u+t)
    linarith

/-- All exceptional empty groups have terminal piece one and a remainder at
most three. Their complete weighted deficit is bounded by the transfer. -/
theorem empty_source (u s next t : ℕ) (ht : 1 ≤ t) (hs : 1 ≤ s)
    (hx : 2 ≤ u+t) (hn : 2 ≤ next) (hneg : normalized u s next t [] < 0) :
    2 ≤ s ∧ t = 1 ∧ 1 ≤ u ∧ u ≤ 3 ∧ -transfer u ≤ normalized u s next t [] := by
  have hval : normalized u s next t [] = ratio (u+t)*donor u s next t [] := by
    simp [normalized,predecessors]
  have hr := one_le_ratio _ hx
  have hd : donor u s next t [] < 0 := by
    by_contra! hd
    rw [hval] at hneg
    linarith [mul_nonneg (show 0 ≤ ratio (u+t) by linarith) hd]
  have hs1 : s ≠ 1 := by
    rintro rfl
    exact (not_lt_of_ge (empty_first_nonneg u next t ht hx hn)) hd
  have hdon := empty_later u s next t hs1
  have hu : 1 ≤ u := by
    by_contra! h
    have h0 : u=0 := by omega
    subst u
    simp at hdon
    split_ifs at hdon with hh
    · subst t
      have : (2:ℚ) ≤ next := by exact_mod_cast hn
      norm_num at hdon
      linarith
    · have : (3:ℚ) ≤ t := by exact_mod_cast (by omega : 3 ≤ t)
      linarith
  have hbonus : 0 ≤ (if u+t=2 then (next:ℚ) else 0) := by split_ifs <;> positivity
  have hu' : (1:ℚ) ≤ u := by exact_mod_cast hu
  have ht1 : t=1 := by
    by_contra h
    have ht' : (2:ℚ) ≤ t := by exact_mod_cast (by omega : 2 ≤ t)
    nlinarith [mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ (u:ℚ)+2 by linarith)]
  subst t
  have hule : u ≤ 3 := by
    by_contra! h
    have hu4 : (4:ℚ) ≤ u := by exact_mod_cast (by omega : 4 ≤ u)
    norm_num at hdon
    linarith
  refine ⟨by omega, rfl, hu, hule, ?_⟩
  rw [hval, hdon]
  have hn' : (2:ℚ) ≤ next := by exact_mod_cast hn
  interval_cases u <;> norm_num [transfer,ratio]
  linarith

private theorem empty_recipient (u s next t : ℕ) (ht : 1 ≤ t) (hx : 2 ≤ u+t)
    (hkeep : 0 ≤ donor u s next t []) :
    charge u s (u+t) ≤ normalized u s next t [] := by
  unfold normalized charge
  simp only [List.sum_nil,add_zero,predecessors]
  have hr := one_le_ratio _ hx
  have hnorm : donor u s next t [] ≤ ratio (u+t)*donor u s next t [] := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) hkeep]
  split_ifs with h
  · obtain ⟨hs,hx2⟩ := h
    subst s
    have ht2 : (2:ℚ) ≤ t := by exact_mod_cast (by omega : 2 ≤ t)
    have hF := empty_first u next t
    unfold transfer
    split_ifs with hu1 hu2 hu3
    · subst u
      simp at hF
      have hh : ¬ (1+t=2) := by omega
      simp [hh] at hF
      linarith
    · subst u
      have hh : ¬ (2+t=2) := by omega
      simp only [if_neg hh] at hF
      norm_num at hF
      linarith
    · subst u
      have hh : ¬ (3+t=2) := by omega
      simp [hh] at hF
      linarith
    · linarith
  · linarith

/-- The ordinary nonempty and retained empty groups pay every assigned
predecessor and the full applicable exceptional charge. The excluded groups
are classified, with their weights, by `empty_source`. -/
theorem group_nonnegative (u s next t : ℕ) (ys : List ℕ)
    (hy : ∀ y ∈ ys, 2 ≤ y) (hz : 2 ≤ s+u) (ht : 1 ≤ t)
    (hx : 2 ≤ u+ys.sum+t) (hkeep : ys = [] → 0 ≤ donor u s next t ys) :
    charge u s (u+ys.sum+t) ≤ normalized u s next t ys := by
  by_cases h : ys = []
  · subst ys
    simp only [List.sum_nil, add_zero] at hx ⊢
    exact empty_recipient u s next t ht hx (hkeep rfl)
  · exact (charge_bound ..).trans (nonempty_groups u s next t ys hy hz ht h)

end Theta3Groups

/-! Exceptional coefficients for orderings whose first part is 1.
All orderings of the remaining parts have the same weight. -/
namespace Theta3Singleton

def factor (y s u : ℕ) : ℤ :=
  if s = 1 ∨ u = 0 then 2*(y:ℤ)-4
  else 2*(y:ℤ)-6 + (((s-2)*(u-1) : ℕ) : ℤ)

def loss (L i : ℕ) : ℤ :=
  if i = 1 ∨ i+2=L then 2 else if L=5 ∧ i=2 then 1 else 0

private theorem baseline (y s u : ℕ) : 2*(y:ℤ)-6 ≤ factor y s u := by
  unfold factor
  split_ifs <;> omega

/-- A negative factor has a unique possible crossing remainder i for each
receiving prefix, and its size is exactly loss(s+i,i). -/
theorem source_profile (y s i : ℕ) (hy : 2 ≤ y) (hs : 1 ≤ s)
    (hneg : factor y s i < 0) :
    y=2 ∧ 2 ≤ s ∧ 1 ≤ i ∧
      (i=1 ∨ s=2 ∨ (s=3 ∧ i=2)) ∧ factor y s i = -loss (s+i) i := by
  have hy2 : y=2 := by have hb := baseline y s i; omega
  subst y
  have hcase : ¬(s=1 ∨ i=0) := by
    intro hh
    norm_num [factor,hh] at hneg
  have hs2 : 2 ≤ s := by omega
  have hi : 1 ≤ i := by omega
  have heq : factor 2 s i = -2 + (((s-2)*(i-1) : ℕ) : ℤ) := by
    norm_num [factor,hcase]
  have hp : (s-2)*(i-1) ≤ 1 := by omega
  by_cases h0 : (s-2)*(i-1)=0
  · have ha := Nat.mul_eq_zero.mp h0
    have hor : i=1 ∨ s=2 := by omega
    have hh : i=1 ∨ i+2=s+i := by omega
    refine ⟨rfl,hs2,hi,by grind,?_⟩
    rw [heq,h0]
    norm_num [loss,hh]
  · have h1 : (s-2)*(i-1)=1 := by omega
    have hs1 := Nat.eq_one_of_mul_eq_one_right h1
    have hi1 := Nat.eq_one_of_mul_eq_one_left h1
    have hs3 : s=3 := by omega
    have hi2 : i=2 := by omega
    subst s i
    norm_num [factor,loss]

private theorem sum_one (U : Finset ℕ) (f : ℕ → ℤ) (a : ℕ) (cap : ℤ)
    (hcap : 0 ≤ cap)
    (h : ∀ i ∈ U, f i ≤ if i=a then cap else 0) : ∑ i ∈ U, f i ≤ cap := by
  apply (Finset.sum_le_sum h).trans
  simp
  split_ifs <;> omega

private theorem sum_two (U : Finset ℕ) (f : ℕ → ℤ) (a b : ℕ)
    (hbound : ∀ i, f i ≤ 2) (h : ∀ i ∈ U, f i ≠ 0 → i=a ∨ i=b) :
    ∑ i ∈ U, f i ≤ 4 := by
  have hpoint (i) (hi : i ∈ U) :
      f i ≤ (if i=a then (2:ℤ) else 0)+(if i=b then (2:ℤ) else 0) := by
    have hb := hbound i
    by_cases hf : f i = 0
    · split_ifs <;> omega
    · have hh := h i hi hf
      split_ifs <;> omega
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib] at hsum
  simp at hsum
  split_ifs at hsum <;> omega

private theorem loss_le_two (L i : ℕ) : loss L i ≤ 2 := by
  unfold loss
  split_ifs <;> omega

/-- U is the set of remainders of transferred negative orderings. Their
corresponding prefix sums differ by at least two. When L=3 and the unique
possible source occurs, its receiving cut has offset one. -/
theorem recipient_nonnegative (L s u : ℕ) (U : Finset ℕ) (hL : 3 ≤ L)
    (hgap : ∀ i ∈ U, i+1 ∉ U)
    (hthree : L=3 → 1 ∈ U → s=1) :
    ∑ i ∈ U, loss L i ≤ factor L s u := by
  have hb := baseline L s u
  by_cases h3 : L = 3
  · subst L
    by_cases h1 : 1 ∈ U
    · have hs := hthree rfl h1
      subst s
      have h := sum_one U (loss 3) 1 2 (by decide) (by
        intro i hi
        simp only [loss]
        split_ifs <;> omega)
      norm_num [factor]
      exact h
    · have hsum : ∑ i ∈ U, loss 3 i = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hh : i ≠ 1 := by rintro rfl; contradiction
        unfold loss
        split_ifs <;> omega
      rw [hsum]
      norm_num at hb
      exact hb
  by_cases h4 : L=4
  · subst L
    have hsingle : ∃ a : ℕ, ∀ i ∈ U, loss 4 i ≤ if i=a then 2 else 0 := by
      by_cases h1 : 1 ∈ U
      · refine ⟨1,?_⟩
        have h2 := hgap 1 h1
        intro i hi
        have hh : i ≠ 2 := by rintro rfl; exact h2 hi
        unfold loss
        split_ifs <;> omega
      · refine ⟨2,?_⟩
        intro i hi
        have hh : i ≠ 1 := by rintro rfl; exact h1 hi
        unfold loss
        split_ifs <;> omega
    obtain ⟨a,ha⟩ := hsingle
    have hsum := sum_one U _ a 2 (by decide) ha
    norm_num at hb
    exact hsum.trans hb
  have hbase : 4 ≤ factor L s u := by omega
  by_cases h5 : L=5 ∧ 2 ∈ U
  · obtain ⟨rfl,h2⟩ := h5
    have h3' := hgap 2 h2
    have h1 : 1 ∉ U := fun hh => (hgap 1 hh) h2
    have hsum := sum_one U (loss 5) 2 1 (by decide) (by
      intro i hi
      have hi1 : i ≠ 1 := by rintro rfl; exact h1 hi
      have hi3 : i ≠ 3 := by rintro rfl; exact h3' hi
      unfold loss
      split_ifs <;> omega)
    omega
  · apply le_trans (sum_two U (loss L) 1 (L-2) (loss_le_two L) ?_) hbase
    intro i hi hn
    have hmid : ¬(L=5 ∧ i=2) := by
      rintro ⟨rfl,rfl⟩
      exact h5 ⟨rfl,hi⟩
    unfold loss at hn
    split_ifs at hn <;> omega

end Theta3Singleton

#print axioms Theta3Groups.group_nonnegative
#print axioms Theta3Groups.empty_source
#print axioms Theta3Singleton.source_profile
#print axioms Theta3Singleton.recipient_nonnegative
