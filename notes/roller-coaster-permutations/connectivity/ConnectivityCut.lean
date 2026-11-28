import ConnectivityExchange

namespace RollerCoaster.CutProof

abbrev pair (a b : ℕ) (p m s : List ℕ) := p ++ a :: (m ++ b :: s)
def Best (l : List ℕ) : Prop := ∀ y : List ℕ, y.Perm l → score y ≤ score l

structure ExchangeLaws : Prop where
  cut : ∀ a p m s, (∀ x ∈ m, x ≠ a ∧ x ≠ a+1) → (∀ x ∈ p, x<a) →
    (∀ x ∈ s, a+1<x) → (p ≠ [] ∨ s ≠ []) →
    score (pair a (a+1) p m s) < score (pair (a+1) a p m s)
  ends : ∀ a m, (∀ x ∈ m, x ≠ a ∧ x ≠ a+1) →
    score (pair a (a+1) [] m []) = score (pair (a+1) a [] m [])
  predHi : ∀ a x p m, (∀ y ∈ p ++ m, y ≠ a ∧ y ≠ a+1) → a+1<x →
    score (pair (a+1) a (p++[x]) m []) < score (pair a (a+1) (p++[x]) m [])
  succHi : ∀ a x m s, (∀ y ∈ m ++ s, y ≠ a ∧ y ≠ a+1) → a+1<x →
    score (pair a (a+1) [] m (x::s)) < score (pair (a+1) a [] m (x::s))
  predLo : ∀ a x p m, (∀ y ∈ p ++ m, y ≠ a ∧ y ≠ a+1) → x<a →
    score (pair a (a+1) (p++[x]) m []) < score (pair (a+1) a (p++[x]) m [])
  succLo : ∀ a x m s, (∀ y ∈ m ++ s, y ≠ a ∧ y ≠ a+1) → x<a →
    score (pair (a+1) a [] m (x::s)) < score (pair a (a+1) [] m (x::s))

theorem exchangeLaws : ExchangeLaws :=
  ⟨Connectivity.cut_improves, Connectivity.endpoints_equal, Connectivity.predecessor_improves,
   Connectivity.successor_improves, Connectivity.predecessor_improves_below,
   Connectivity.successor_improves_below⟩

private theorem front (a b : ℕ) (p m s : List ℕ) :
    (pair a b p m s).Perm (a::b::((p++m)++s)) := by
  apply List.Perm.trans List.perm_middle
  apply List.Perm.cons
  simpa only [List.append_assoc] using (List.perm_middle (a:=b) (l₁:=p++m) (l₂:=s))

private theorem swapped (a b : ℕ) (p m s : List ℕ) :
    (pair a b p m s).Perm (pair b a p m s) :=
  (front a b p m s).trans ((List.Perm.swap ..).trans (front b a p m s).symm)

private theorem clean {a b : ℕ} {p m s : List ℕ} (hn : (pair a b p m s).Nodup)
    {x : ℕ} (hx : x ∈ (p++m)++s) : x ≠ a ∧ x ≠ b := by
  have h := (front a b p m s).nodup_iff.mp hn
  rw [List.nodup_cons, List.nodup_cons] at h
  exact ⟨fun e ↦ h.1 (List.mem_cons_of_mem _ (e ▸ hx)), fun e ↦ h.2.1 (e ▸ hx)⟩

private theorem blocked {a b : ℕ} {p m s : List ℕ}
    (hb : Best (pair a b p m s)) :
    ¬ score (pair a b p m s) < score (pair b a p m s) :=
  not_lt_of_ge (hb _ (swapped b a p m s))

private theorem best_ends (laws : ExchangeLaws) (a : ℕ) (l r : List ℕ)
    (hb : Best (pair a (a+1) [] (l++r) []))
    (hn : (pair a (a+1) [] (l++r) []).Nodup) :
    Best (pair (a+1) a [] (l++r) []) := by
  have he := laws.ends a (l++r) (fun _ h ↦ clean hn (by simpa using h))
  intro y hy
  exact (hb y (hy.trans (swapped (a+1) a [] (l++r) []))).trans he.le

private theorem suffix_short (laws : ExchangeLaws) (a : ℕ) (l r : List ℕ)
    (hb : Best (pair a (a+1) [] (l++r) []))
    (hn : (pair a (a+1) [] (l++r) []).Nodup)
    (hr : ∀ x ∈ r, a+1<x) (hmem : 2 ≤ r.length → a+2 ∈ r) : r.length ≤ 1 := by
  by_contra! hlen
  obtain ⟨u,v,hrv⟩ := List.append_of_mem (hmem hlen)
  subst r
  have hb' := best_ends laws a l (u++(a+2)::v) hb hn
  have hn' := (swapped a (a+1) [] (l++(u++(a+2)::v)) []).nodup_iff.mp hn
  have hu : u = [] := by
    rcases List.eq_nil_or_concat u with h | ⟨us,x,h⟩
    · exact h
    · exfalso
      rw [List.concat_eq_append] at h
      subst u
      let p := a :: (l ++ us)
      have he : pair (a+2) (a+1) (p++[x]) v [] =
          pair a (a+1) [] (l++((us++[x])++(a+2)::v)) [] := by simp [pair,p,List.append_assoc]
      have hnd := he.symm ▸ hn
      apply blocked (he.symm ▸ hb)
      apply laws.predHi
      · intro y hy
        have hclean := clean hnd (x:=y) (by simpa [List.mem_append,or_assoc] using
          (show y ∈ ((p++[x])++v)++[] from by
            simp only [List.mem_append, List.not_mem_nil, or_false] at hy ⊢
            tauto))
        exact ⟨hclean.2,hclean.1⟩
      · have ho := hr x (by simp)
        have hclean := clean hnd (x:=x) (by simp)
        omega
  subst u
  cases v with
  | nil => simp at hlen
  | cons x vs =>
    let s := vs ++ [a]
    have he : pair (a+1) (a+2) [] l (x::s) =
        pair (a+1) a [] (l++([]++(a+2)::x::vs)) [] := by simp [pair,s,List.append_assoc]
    have hnd := he.symm ▸ hn'
    apply blocked (he.symm ▸ hb')
    apply laws.succHi
    · intro y hy
      apply clean hnd
      simp only [List.mem_append,List.mem_cons, List.not_mem_nil, false_or] at hy ⊢
      tauto
    · have ho := hr x (by simp)
      have hclean := clean hnd (x:=x) (by simp)
      omega

private theorem prefix_short (laws : ExchangeLaws) (a : ℕ) (l r : List ℕ)
    (hb : Best (pair a (a+1) [] (l++r) []))
    (hn : (pair a (a+1) [] (l++r) []).Nodup)
    (hl : ∀ x ∈ l, x<a) (hmem : 2 ≤ l.length → a-1 ∈ l ∧ 0<a) : l.length ≤ 1 := by
  by_contra! hlen
  obtain ⟨ha,ha'⟩ := hmem hlen
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha'.ne'
  simp only [Nat.succ_sub_one] at ha
  obtain ⟨u,v,huv⟩ := List.append_of_mem ha
  subst l
  have hb' := best_ends laws (b+1) (u++b::v) r hb hn
  have hn' := (swapped (b+1) (b+2) [] ((u++b::v)++r) []).nodup_iff.mp hn
  have hempty : v = [] := by
    cases v with
    | nil => rfl
    | cons x vs =>
      exfalso
      let s := vs ++ r ++ [b+2]
      have he : pair (b+1) b [] u (x::s) =
          pair (b+1) (b+2) [] ((u++b::x::vs)++r) [] := by simp [pair,s,List.append_assoc]
      have hnd := he.symm ▸ hn
      apply blocked (he.symm ▸ hb)
      apply laws.succLo
      · intro y hy
        have hclean := clean hnd (x:=y) (by
          simp only [List.mem_append,List.mem_cons,List.not_mem_nil,false_or] at hy ⊢
          tauto)
        exact ⟨hclean.2,hclean.1⟩
      · have ho := hl x (by simp)
        have hclean := clean hnd (x:=x) (by simp)
        omega
  subst v
  rcases List.eq_nil_or_concat u with hu | ⟨us,x,hu⟩
  · simp [hu] at hlen
  · rw [List.concat_eq_append] at hu
    subst u
    let p := (b+2)::us
    have he : pair b (b+1) (p++[x]) r [] =
        pair (b+2) (b+1) [] (((us++[x])++b::[])++r) [] := by simp [pair,p,List.append_assoc]
    have hnd := he.symm ▸ hn'
    apply blocked (he.symm ▸ hb')
    apply laws.predLo
    · intro y hy
      apply clean hnd
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hy ⊢
      tauto
    · have ho := hl x (by simp)
      have hclean := clean hnd (x:=x) (by simp)
      omega

/-- A cut separating the smaller labels from the larger labels in a maximizing permutation
has at most two positions on either side. -/
theorem block_bounds (laws : ExchangeLaws) (a : ℕ) (p q : List ℕ)
    (hb : Best (p++q)) (hn : (p++q).Nodup) (hp : ∀ x ∈ p, x ≤ a)
    (hq : ∀ x ∈ q, a < x) (hm : a ∈ p) (hm' : a+1 ∈ q)
    (hprev : 3 ≤ p.length → a-1 ∈ p ∧ 0 < a)
    (hnext : 3 ≤ q.length → a+2 ∈ q) : p.length ≤ 2 ∧ q.length ≤ 2 := by
  obtain ⟨u,l,hp'⟩ := List.append_of_mem hm
  obtain ⟨r,v,hq'⟩ := List.append_of_mem hm'
  subst p
  subst q
  have he : pair a (a+1) u (l++r) v = (u++a::l)++(r++(a+1)::v) := by
    simp [pair,List.append_assoc]
  have hnd := he.symm ▸ hn
  have hbest := he.symm ▸ hb
  have huv : u = [] ∧ v = [] := by
    by_contra! h
    apply blocked hbest
    apply laws.cut
    · intro x hx
      exact clean hnd (by simp only [List.mem_append] at hx ⊢; tauto)
    · intro x hx
      have ho := hp x (by simp [hx])
      have hc := clean hnd (x:=x) (by simp [hx])
      omega
    · intro x hx
      have ho := hq x (by simp [hx])
      have hc := clean hnd (x:=x) (by simp [hx])
      omega
    · tauto
  rcases huv with ⟨rfl,rfl⟩
  have hl : l.length ≤ 1 := by
    apply prefix_short laws a l r hbest hnd
    · intro x hx
      have ho := hp x (by simp [hx])
      have hc := clean hnd (x:=x) (by simp [hx])
      omega
    · intro h
      obtain ⟨hm,hpos⟩ := hprev (by simp; omega)
      simp only [List.nil_append,List.mem_cons] at hm
      exact ⟨hm.resolve_left (by omega),hpos⟩
  have hr : r.length ≤ 1 := by
    apply suffix_short laws a l r hbest hnd
    · intro x hx
      have ho := hq x (by simp [hx])
      have hc := clean hnd (x:=x) (by simp [hx])
      omega
    · intro h
      have hm := hnext (by simp; omega)
      simpa using hm
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

end RollerCoaster.CutProof

#print axioms RollerCoaster.CutProof.block_bounds
