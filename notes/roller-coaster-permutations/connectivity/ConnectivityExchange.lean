import Ratio

namespace RollerCoaster.Connectivity

abbrev up (a : ℕ) (P M S : List ℕ) := P ++ a :: (M ++ (a+1) :: S)
abbrev down (a : ℕ) (P M S : List ℕ) := P ++ (a+1) :: (M ++ a :: S)

private def clean (a : ℕ) (l : List ℕ) := ∀ x ∈ l, x ≠ a ∧ x ≠ a+1

private theorem clean_app {a : ℕ} {p q : List ℕ} :
    clean a (p++q) ↔ clean a p ∧ clean a q := by
  constructor
  · intro h
    exact ⟨fun x hx => h x (List.mem_append_left _ hx),
      fun x hx => h x (List.mem_append_right _ hx)⟩
  · rintro ⟨hp,hq⟩ x hx
    exact (List.mem_append.mp hx).elim (hp x) (hq x)

private theorem clean_pre {a x : ℕ} {q : List ℕ}
    (hx : x ≠ a ∧ x ≠ a+1) (hq : clean a q) : clean a (x::q) := by
  simpa [clean] using And.intro hx hq

private theorem clean_cons {a x : ℕ} {l : List ℕ} (h : clean a (x::l)) :
    (x ≠ a ∧ x ≠ a+1) ∧ clean a l :=
  ⟨h x (by simp),fun y hy => h y (by simp [hy])⟩

private def spike (x y z : ℕ) : ℤ := if isTurn x y z then 1 else 0

private def T (l : List ℕ) : ℤ := turns l

private def extra (x : ℕ) : List ℕ → ℤ
  | y :: z :: _ => spike x y z
  | _ => 0

private theorem T_cons (x : ℕ) (l : List ℕ) : T (x::l) = extra x l + T l := by
  match l with
  | [] | [_] => rfl
  | y::z::l => simp [T,extra,spike,turns]

private theorem left_spike (a x y : ℕ) (h : x ≠ a ∧ x ≠ a+1) :
    spike a x y = spike (a+1) x y := by
  simp only [spike,isTurn,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  split_ifs <;> omega

private theorem right_spike (a x y : ℕ) (h : x ≠ a ∧ x ≠ a+1) :
    spike y x a = spike y x (a+1) := by
  simp only [spike,isTurn,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  split_ifs <;> omega

private theorem center_spike (a x y : ℕ)
    (hx : x ≠ a ∧ x ≠ a+1) (hy : y ≠ a ∧ y ≠ a+1) :
    spike x a y = spike x (a+1) y := by
  simp only [spike,isTurn,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  split_ifs <;> omega

private def leftSign (a x : ℕ) : ℤ := if x < a then 1 else -1
private def rightSign (a x : ℕ) : ℤ := if a+1 < x then 1 else -1

private theorem left_edge (a x : ℕ) (h : x ≠ a ∧ x ≠ a+1) :
    spike x (a+1) a - spike x a (a+1) = leftSign a x := by
  simp [spike,isTurn,leftSign]
  split_ifs <;> omega

private theorem right_edge (a x : ℕ) (h : x ≠ a ∧ x ≠ a+1) :
    spike (a+1) a x - spike a (a+1) x = rightSign a x := by
  simp [spike,isTurn,rightSign]
  split_ifs <;> omega

private def lastVal (a : ℕ) : List ℕ → ℤ
  | [] => 0
  | [x] => leftSign a x
  | _::y::l => lastVal a (y::l)

private def firstVal (a : ℕ) : List ℕ → ℤ
  | [] => 0
  | x::_ => rightSign a x

private def firstClean (a : ℕ) : List ℕ → Prop
  | [] => True
  | x::_ => x ≠ a ∧ x ≠ a+1

private theorem head_clean {a : ℕ} {l : List ℕ} (h : clean a l) : firstClean a l := by
  cases l with
  | nil => trivial
  | cons _ _ => exact (clean_cons h).1

/-- Changing a single label has no effect if neither of its immediate neighbors
is one of the two consecutive values being interchanged. -/
private theorem single (a : ℕ) (P S : List ℕ) (hp : clean a P) (hs : firstClean a S) :
    T (P ++ a::S) = T (P ++ (a+1)::S) := by
  induction P with
  | nil =>
    simp only [List.nil_append,T_cons]
    congr 1
    match S with
    | [] | [_] => rfl
    | x::y::_ => exact left_spike a x y hs
  | cons x P ih =>
    have ⟨hx,hp'⟩ := clean_cons hp
    simp only [List.cons_append,T_cons,ih hp']
    congr 1
    match P with
    | [] =>
      match S with
      | [] => rfl
      | y::_ => exact center_spike a x y hx hs
    | [y] => exact right_spike a y x (clean_cons hp').1
    | y::z::_ => rfl

private theorem pair_delta (a : ℕ) (P M S : List ℕ)
    (hp : clean a P) (hm : clean a M) (hs : clean a S) :
    T (down a P M S) - T (up a P M S) =
      if M = [] then lastVal a P + firstVal a S else 0 := by
  induction P with
  | nil =>
    cases M with
    | nil =>
      simp only [down,up,List.nil_append,lastVal,zero_add]
      have hsingle := single a [] S (by simp [clean]) (head_clean hs)
      simp only [List.nil_append] at hsingle
      rw [T_cons (a+1),T_cons a ((a+1)::S),hsingle]
      cases S with
      | nil => simp [extra,firstVal]
      | cons x S =>
        simp only [extra,firstVal]
        have he := right_edge a x (clean_cons hs).1
        simp only [if_true] at *
        omega
    | cons m M =>
      have ⟨hmem,hm'⟩ := clean_cons hm
      have hs₁ := single a [] (m::(M ++ a::S)) (by simp [clean]) hmem
      have hs₂ := single a (m::M) S hm (head_clean hs)
      simp only [List.nil_append] at hs₁
      simp only [List.cons_append] at hs₂
      change T ((a+1)::m::(M ++ a::S)) - T (a::m::(M ++ (a+1)::S)) = 0
      rw [← hs₁,T_cons,T_cons a (m::(M ++ (a+1)::S)),hs₂]
      cases M with
      | nil =>
        simp only [List.nil_append,extra]
        have he := right_spike a m a hmem
        omega
      | cons m' M => simp [extra]
  | cons x P ih =>
    have ⟨hx,hp'⟩ := clean_cons hp
    have hrec := ih hp'
    change T (x :: down a P M S) - T (x :: up a P M S) = _
    rw [T_cons,T_cons]
    cases P with
    | nil =>
      cases M with
      | nil =>
        simp only [List.nil_append,down,up,extra,lastVal,zero_add] at *
        have he := left_edge a x hx
        simp only [if_true] at *
        omega
      | cons m M =>
        simp only [down,up,List.nil_append,List.cons_append,extra,
          List.cons_ne_nil,if_false] at *
        have he := center_spike a x m hx (clean_cons hm).1
        omega
    | cons y P =>
      cases P with
      | nil =>
        have he := right_spike a y x (clean_cons hp').1
        simp [up,down,extra,lastVal] at *
        omega
      | cons z P =>
        simp [up,down,extra,lastVal] at *
        omega

private def total (l : List ℕ) (f : List ℕ → ℤ) : ℤ :=
  ((subsequences l).map f).sum

private theorem tot_cons (x : ℕ) (l : List ℕ) (f : List ℕ → ℤ) :
    total (x::l) f = total l f + total l (fun p => f (x::p)) := by
  simp [total,subsequences,List.map_map,Function.comp_def]

private theorem tot_nil (f : List ℕ → ℤ) : total [] f = f [] := by
  simp [total,subsequences]

private theorem tot_add (l : List ℕ) (f g : List ℕ → ℤ) :
    total l (fun s => f s + g s) = total l f + total l g := by
  induction l generalizing f g with
  | nil => simp [tot_nil]
  | cons x l ih =>
    rw [tot_cons,tot_cons x l f,tot_cons x l g,ih,ih (fun s => f (x::s)) (fun s => g (x::s))]
    ring

private theorem tot_sub (l : List ℕ) (f g : List ℕ → ℤ) :
    total l (fun s => f s - g s) = total l f - total l g := by
  induction l generalizing f g with
  | nil => simp [tot_nil]
  | cons x l ih =>
    rw [tot_cons,tot_cons x l f,tot_cons x l g,ih,ih (fun s => f (x::s)) (fun s => g (x::s))]
    ring

private theorem tot_append (l r : List ℕ) (f : List ℕ → ℤ) :
    total (l++r) f = total l (fun p => total r (fun s => f (p++s))) := by
  induction l generalizing f with
  | nil => simp [tot_nil]
  | cons x l ih => simp [tot_cons,ih]

private theorem tot_zero (l : List ℕ) : total l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [tot_cons,ih]

private theorem tot_one_empty (l : List ℕ) (z : ℤ) :
    total l (fun p => if p = [] then z else 0) = z := by
  induction l with
  | nil => simp [tot_nil]
  | cons x l ih => simp [tot_cons,ih,tot_zero]

private theorem tot_congr (l : List ℕ) {f g : List ℕ → ℤ}
    (h : ∀ p ∈ subsequences l, f p = g p) : total l f = total l g :=
  congrArg List.sum (List.map_congr_left h)

private theorem sub_clean {a : ℕ} {l p : List ℕ} (h : clean a l)
    (hp : p ∈ subsequences l) : clean a p := by
  induction l generalizing p with
  | nil =>
    have he := List.mem_singleton.mp hp
    subst p
    exact h
  | cons x l ih =>
    have ⟨hx,hl⟩ := clean_cons h
    rw [subsequences,List.mem_append] at hp
    rcases hp with hp | hp
    · exact ih hl hp
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      simpa [clean] using And.intro hx (ih hl hq)

private theorem Zruns_eq (l : List ℕ) :
    (runs l : ℤ) = T l + (if 3 ≤ l.length then 1 else 0) := by
  match l with
  | [] | [_] | [_,_] => simp [T,runs,turns]
  | x::y::z::l => simp [T,runs]; omega

private theorem literal_score (l : List ℕ) : (score l : ℤ) = total l (fun s => runs s) := by
  simp [score,total,List.map_map,Function.comp_def]

private theorem marked_total (a b : ℕ) (p M S : List ℕ) (f : List ℕ → ℤ) :
    total (a::(M++b::S)) (fun s => f (p++s)) =
    total M (fun m => total S (fun s =>
       (f (p++m++s) + f (p++m++b::s)) +
       (f (p++a::(m++s)) + f (p++a::(m++b::s))))) := by
  rw [tot_cons,tot_append,tot_append]
  simp only [tot_cons,List.append_assoc]
  rw [← tot_add]
  apply tot_congr
  intro m hm
  simp only [tot_add]

/-- The exact change in the original all-subsequence score depends only on
the nearest retained entries outside the pair. -/
private theorem exchange_identity (a : ℕ) (P M S : List ℕ)
    (hp : clean a P) (hm : clean a M) (hs : clean a S) :
    (score (down a P M S) : ℤ) - score (up a P M S) =
    total P (fun p => total S (fun s => lastVal a p + firstVal a s)) := by
  rw [literal_score,literal_score,down,up,tot_append,tot_append,← tot_sub]
  apply tot_congr
  intro p hp'
  have hpc := sub_clean hp hp'
  rw [marked_total (a+1) a p M S (fun z => (runs z : ℤ)),
    marked_total a (a+1) p M S (fun z => (runs z : ℤ)),← tot_sub]
  calc
    _ = total M (fun m => if m = [] then
        total S (fun s => lastVal a p + firstVal a s) else 0) := by
      apply tot_congr
      intro m hm'
      have hmc := sub_clean hm hm'
      rw [← tot_sub]
      by_cases hem : m = []
      all_goals
        try rw [if_neg hem,← tot_zero S]
        try rw [if_pos hem]
        apply tot_congr
        intro s hs'
        have hsc := sub_clean hs hs'
        have hpm : clean a (p++m) := clean_app.mpr ⟨hpc,hmc⟩
        have hms : clean a (m++s) := clean_app.mpr ⟨hmc,hsc⟩
        have hb := single a (p++m) s hpm (head_clean hsc)
        have ha := single a p (m++s) hpc (head_clean hms)
        have hc := pair_delta a p m s hpc hmc hsc
        simp only [Zruns_eq,List.length_append,List.length_cons] 
        simp only [up,down,hem,if_true,if_false] at hc
        first | subst m; simp only [List.nil_append,List.append_nil] at *; omega | omega
    _ = _ := tot_one_empty _ _

private theorem self_mem (l : List ℕ) : l ∈ subsequences l := by
  induction l with
  | nil => simp [subsequences]
  | cons x l ih => simp [subsequences,ih]

private theorem empty_mem (l : List ℕ) : [] ∈ subsequences l := by
  induction l with
  | nil => simp [subsequences]
  | cons x l ih => simp [subsequences,ih]

private theorem sub_forall {f : ℕ → Prop} {l p : List ℕ} (h : ∀ x ∈ l, f x)
    (hp : p ∈ subsequences l) : ∀ x ∈ p, f x := by
  induction l generalizing p with
  | nil =>
    have := List.mem_singleton.mp hp
    subst p
    simp
  | cons x l ih =>
    have hl := fun y (hy : y ∈ l) => h y (by simp [hy])
    rcases List.mem_append.mp hp with hp | hp
    · exact ih hl hp
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      simpa using And.intro (h x (by simp)) (ih hl hq)

private theorem total_nonneg (l : List ℕ) (f : List ℕ → ℤ)
    (h : ∀ p ∈ subsequences l, 0 ≤ f p) : 0 ≤ total l f := by
  apply List.sum_nonneg
  simpa using h

private theorem list_pos {l : List ℤ} (h : ∀ z ∈ l, 0 ≤ z) {x : ℤ}
    (hx : x ∈ l) (hx' : 0 < x) : 0 < l.sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := fun y (hy : y ∈ l) => h y (by simp [hy])
    have hsum := List.sum_nonneg hl
    simp only [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := ih hl hx
      omega

private theorem total_pos (l : List ℕ) (f : List ℕ → ℤ)
    (h : ∀ p ∈ subsequences l, 0 ≤ f p) {v : List ℕ} (hv : v ∈ subsequences l)
    (hv' : 0 < f v) : 0 < total l f :=
  list_pos (by simpa using h) (List.mem_map_of_mem hv) hv'

private theorem last_below (a : ℕ) (p : List ℕ) (h : ∀ y ∈ p, y < a) :
    lastVal a p = if p=[] then 0 else 1 := by
  match p with
  | [] => rfl
  | [x] => simp [lastVal,leftSign,h]
  | x::y::p =>
    simpa [lastVal] using last_below a (y::p) (fun z hz => h z (by simp [hz]))

private theorem first_above (a : ℕ) (p : List ℕ) (h : ∀ y ∈ p, a+1<y) :
    firstVal a p = if p=[] then 0 else 1 := by
  cases p with
  | nil => rfl
  | cons x p => simp [firstVal,rightSign,h]

theorem cut_improves (a : ℕ) (P M S : List ℕ)
    (hM : ∀ x ∈ M, x ≠ a ∧ x ≠ a+1) (hP : ∀ x ∈ P, x<a)
    (hS : ∀ x ∈ S, a+1<x) (hne : P ≠ [] ∨ S ≠ []) :
    score (up a P M S) < score (down a P M S) := by
  have delta := exchange_identity a P M S (fun x hx => by have := hP x hx; omega) hM
    (fun x hx => by have := hS x hx; omega)
  have h0 : ∀ p ∈ subsequences P, ∀ s ∈ subsequences S, 0 ≤ lastVal a p + firstVal a s := by
    intro p hp s hs
    rw [last_below _ _ (sub_forall hP hp),first_above _ _ (sub_forall hS hs)]
    split_ifs <;> decide
  have h1 : 0 < lastVal a P + firstVal a S := by
    rw [last_below _ _ hP,first_above _ _ hS]
    rcases hne with hn | hn <;> simp [hn] <;> split <;> decide
  have hh := total_pos P _ (fun p hp => total_nonneg S _ (h0 p hp)) (self_mem P)
    (total_pos S _ (h0 P (self_mem P)) (self_mem S) h1)
  omega

theorem endpoints_equal (a : ℕ) (M : List ℕ) (hM : ∀ x ∈ M, x ≠ a ∧ x ≠ a+1) :
    score (up a [] M []) = score (down a [] M []) := by
  have h := exchange_identity a [] M [] (by simp [clean]) hM (by simp [clean])
  simp only [tot_nil,lastVal,firstVal,add_zero] at h
  omega

private theorem last_append (a x : ℕ) (p : List ℕ) :
    lastVal a (p++[x]) = leftSign a x := by
  match p with
  | [] => rfl
  | [_] => rfl
  | y::z::p => exact last_append a x (z::p)

private theorem last_bound (a : ℕ) (p : List ℕ) : lastVal a p ≤ 1 := by
  match p with
  | [] => norm_num [lastVal]
  | [x] => simp [lastVal,leftSign]; split <;> decide
  | y::z::p => exact last_bound a (z::p)

private theorem first_bound (a : ℕ) (p : List ℕ) : -1 ≤ firstVal a p := by
  cases p with
  | nil => norm_num [firstVal]
  | cons x p => simp [firstVal,rightSign]; split <;> decide

theorem predecessor_improves (a x : ℕ) (P M : List ℕ)
    (hf : ∀ y ∈ P ++ M, y ≠ a ∧ y ≠ a+1) (hx : a+1<x) :
    score (down a (P ++ [x]) M []) < score (up a (P ++ [x]) M []) := by
  have ⟨hp,hm⟩ : clean a P ∧ clean a M := clean_app.mp hf
  have he := exchange_identity a (P++[x]) M [] (clean_app.mpr ⟨hp, clean_pre (by omega) (by simp [clean])⟩) hm
    (by simp [clean])
  simp only [tot_nil,firstVal,add_zero,tot_append,tot_cons,List.append_nil,
    last_append] at he
  have hsign : leftSign a x = -1 := by simp [leftSign,show ¬x<a by omega]
  rw [hsign] at he
  have hz := total_pos P (fun p => 0 - (lastVal a p + -1))
    (fun p _ => by have := last_bound a p; omega) (empty_mem P) (by norm_num [lastVal])
  rw [tot_sub,tot_zero] at hz
  omega

theorem successor_improves (a x : ℕ) (M S : List ℕ)
    (hf : ∀ y ∈ M ++ S, y ≠ a ∧ y ≠ a+1) (hx : a+1<x) :
    score (up a [] M (x::S)) < score (down a [] M (x::S)) := by
  have ⟨hm,hs⟩ : clean a M ∧ clean a S := clean_app.mp hf
  have he := exchange_identity a [] M (x::S) (by simp [clean]) hm
    (clean_pre (by omega) hs)
  simp only [tot_nil,lastVal,zero_add,tot_cons,firstVal,← tot_add] at he
  have hsign : rightSign a x = 1 := by simp [rightSign,hx]
  rw [hsign] at he
  have hz := total_pos S (fun s => firstVal a s + 1)
    (fun s _ => by have := first_bound a s; omega) (empty_mem S) (by norm_num [firstVal])
  simp only [firstVal] at hz
  omega

private theorem last_lower (a : ℕ) (p : List ℕ) : -1 ≤ lastVal a p := by
  match p with
  | [] => norm_num [lastVal]
  | [x] => simp only [lastVal,leftSign]; split <;> decide
  | y::z::p => exact last_lower a (z::p)

private theorem first_upper (a : ℕ) (p : List ℕ) : firstVal a p ≤ 1 := by
  cases p with
  | nil => norm_num [firstVal]
  | cons x p => simp only [firstVal,rightSign]; split <;> decide

theorem predecessor_improves_below (a x : ℕ) (P M : List ℕ)
    (hf : ∀ y ∈ P ++ M, y ≠ a ∧ y ≠ a+1) (hx : x<a) :
    score (up a (P ++ [x]) M []) < score (down a (P ++ [x]) M []) := by
  have ⟨hp,hm⟩ : clean a P ∧ clean a M := clean_app.mp hf
  have he := exchange_identity a (P++[x]) M [] (clean_app.mpr ⟨hp, clean_pre (by omega) (by simp [clean])⟩) hm
    (by simp [clean])
  simp only [tot_nil,firstVal,add_zero,tot_append,tot_cons,List.append_nil,
    last_append] at he
  have hsign : leftSign a x = 1 := by simp [leftSign,hx]
  rw [hsign] at he
  have hz := total_pos P (fun p => lastVal a p + 1)
    (fun p _ => by have := last_lower a p; omega) (empty_mem P) (by norm_num [lastVal])
  omega

theorem successor_improves_below (a x : ℕ) (M S : List ℕ)
    (hf : ∀ y ∈ M ++ S, y ≠ a ∧ y ≠ a+1) (hx : x<a) :
    score (down a [] M (x::S)) < score (up a [] M (x::S)) := by
  have ⟨hm,hs⟩ : clean a M ∧ clean a S := clean_app.mp hf
  have he := exchange_identity a [] M (x::S) (by simp [clean]) hm
    (clean_pre (by omega) hs)
  simp only [tot_nil,lastVal,zero_add,tot_cons,firstVal,← tot_add] at he
  have hsign : rightSign a x = -1 := by simp [rightSign,show ¬a+1<x by omega]
  rw [hsign] at he
  have hz := total_pos S (fun p => 0 - (firstVal a p + -1))
    (fun p _ => by have := first_upper a p; omega) (empty_mem S) (by norm_num [firstVal])
  rw [tot_sub,tot_zero] at hz
  simp only [firstVal] at hz
  omega

end RollerCoaster.Connectivity

#print axioms RollerCoaster.Connectivity.cut_improves
#print axioms RollerCoaster.Connectivity.endpoints_equal
#print axioms RollerCoaster.Connectivity.predecessor_improves
#print axioms RollerCoaster.Connectivity.successor_improves
#print axioms RollerCoaster.Connectivity.predecessor_improves_below
#print axioms RollerCoaster.Connectivity.successor_improves_below
