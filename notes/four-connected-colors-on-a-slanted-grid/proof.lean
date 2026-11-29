import OMAStatements.S_oeis_a165386

-- Credit: @pmaster
-- A coloring is connected iff each corner-pinned Boolean assignment, constant
-- across like-colored edges, is zero. A three-bit frontier suffices to test it.

namespace SlantedGrid
open OMA.S_oeis_a165386

abbrev Cell (n : ℕ) := Fin 3 × Fin n
abbrev Grid (n : ℕ) := Cell n → Fin 4

def root (n : ℕ) (hn : 2 ≤ n) (c : Fin 4) : Cell n :=
  (if c.val < 2 then 0 else 2,
   if c.val % 2 = 0 then ⟨0, by omega⟩ else ⟨n-1, by omega⟩)

theorem root_color {n : ℕ} (hn : 2 ≤ n) {f : Grid n} (hf : CornersOK f)
    (c : Fin 4) : f (root n hn c) = c := by
  have h := hf (root n hn c)
  fin_cases c
  · exact h.1 rfl rfl
  · exact h.2.1 rfl rfl
  · exact h.2.2.1 rfl rfl
  · exact h.2.2.2 rfl rfl

def Respect {n : ℕ} (f : Grid n) (b : Cell n → Bool) : Prop :=
  ∀ x y, Adj x y → f x = f y → b x = b y

def Joined {n : ℕ} (f : Grid n) (x y : Cell n) : Prop :=
  Relation.ReflTransGen (fun v w => Adj v w ∧ f v = f w) x y

private theorem flip_adj {n : ℕ} {x y : Cell n} (h : Adj x y) : Adj y x := by
  unfold Adj at h ⊢
  omega

private theorem flip_joined {n : ℕ} {f : Grid n} {x y : Cell n}
    (h : Joined f x y) : Joined f y x := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact (.single ⟨flip_adj he.1, he.2.symm⟩ : Joined f _ _).trans ih

private theorem color_path {n : ℕ} {f : Grid n} {x y : Cell n} {c : Fin 4}
    (hc : f x = c) (h : Joined f x y) :
    f y = c ∧ Relation.ReflTransGen (fun v w => Adj v w ∧ f v = c ∧ f w = c) x y := by
  induction h with
  | refl => exact ⟨hc,.refl⟩
  | tail _ he ih =>
    have hy := he.2.symm.trans ih.1
    exact ⟨hy,ih.2.tail ⟨he.1,ih.1,hy⟩⟩

private theorem constant_on_path {n : ℕ} {f : Grid n} {b : Cell n → Bool}
    (h : Respect f b) {x y : Cell n} (p : Joined f x y) : b x = b y := by
  induction p with
  | refl => rfl
  | tail _ he ih => exact ih.trans (h _ _ he.1 he.2)

private theorem joined_of_color {n : ℕ} {f : Grid n} {c : Fin 4} {x y : Cell n}
    (p : Relation.ReflTransGen (fun v w => Adj v w ∧ f v = c ∧ f w = c) x y) :
    Joined f x y := by
  induction p with
  | refl => exact .refl
  | tail _ he ih => exact ih.tail ⟨he.1,he.2.1.trans he.2.2.symm⟩

theorem connected_iff_bits {n : ℕ} (hn : 2 ≤ n) (f : Grid n) (corners : CornersOK f) :
    (∀ c, ClassConnected f c) ↔
      ∀ b : Cell n → Bool, Respect f b → (∀ c, b (root n hn c) = false) →
        ∀ v, b v = false := by
  classical
  have color := root_color hn corners
  constructor
  · intro h b hb hp v
    have p := h (f v) (root n hn (f v)) v (color _) rfl
    exact (constant_on_path hb (joined_of_color p)).symm.trans (hp _)
  · intro h
    let b : Cell n → Bool := fun v => decide (¬ Joined f (root n hn (f v)) v)
    have hb : Respect f b := by
      intro x y had hcol
      have edge : Joined f x y := .single ⟨had,hcol⟩
      have eqv : Joined f (root n hn (f x)) x ↔ Joined f (root n hn (f y)) y := by
        rw [← hcol]
        exact ⟨fun p => p.trans edge, fun p => p.trans (flip_joined edge)⟩
      change decide (¬ _) = decide (¬ _)
      rw [eqv]
    have hp (c : Fin 4) : b (root n hn c) = false := by
      simp only [b,color,decide_eq_false_iff_not,not_not]
      exact Relation.ReflTransGen.refl
    have anchored (v : Cell n) : Joined f (root n hn (f v)) v := by
      simpa [b] using h b hb hp v
    intro c x y hx hy
    have px := anchored x
    have py := anchored y
    rw [hx] at px
    rw [hy] at py
    exact (color_path hx ((flip_joined px).trans py)).2

abbrev Col (α : Type) := Fin 3 → α

def scan {n : ℕ} {α : Type} (f : Cell n → α) : Fin n → Col α :=
  fun i r => f (r,i)

def across (a b : Col (Fin 4)) (u v : Col Bool) : Prop :=
  ∀ i j, i = j ∨ i.val = j.val+1 → a i = b j → u i = v j

theorem respect_iff_across {n : ℕ} (f : Grid (n+1)) (b : Cell (n+1) → Bool) :
    Respect f b ↔ ∀ k : Fin n,
      across (scan f k.castSucc) (scan f k.succ) (scan b k.castSucc) (scan b k.succ) := by
  constructor
  · intro h k i j hij he
    apply h _ _ ?_ he
    rcases hij with rfl | hv
    · simp [Adj,Fin.val_succ]
    · change ((i.val : ℤ) - j.val).natAbs +
          ((i.val + (k.val : ℤ)) - (j.val + (k.val + 1 : ℕ) : ℤ)).natAbs = 1
      omega
  · intro h ⟨i,x⟩ ⟨j,y⟩ adj colors
    unfold Adj at adj
    change ((i.val : ℤ)-j.val).natAbs +
      ((i.val+(x.val : ℤ))-(j.val+(y.val : ℤ))).natAbs = 1 at adj
    have cases : (x.val+1=y.val ∧ (i=j ∨ i.val=j.val+1)) ∨
        (y.val+1=x.val ∧ (j=i ∨ j.val=i.val+1)) := by
      by_cases e : i = j
      · subst j
        omega
      · have e' : i.val ≠ j.val := by intro t; exact e (Fin.ext t)
        omega
    rcases cases with ⟨hs,he⟩ | ⟨hs,he⟩
    · let k : Fin n := ⟨x.val,by omega⟩
      have hx : k.castSucc = x := Fin.ext rfl
      have hy : k.succ = y := Fin.ext hs
      have edge := h k i j he
      simpa only [scan,hx,hy] using edge (by simpa only [scan,hx,hy] using colors)
    · let k : Fin n := ⟨y.val,by omega⟩
      have hy : k.castSucc = y := Fin.ext rfl
      have hx : k.succ = x := Fin.ext hs
      have edge := h k j i he
      simpa only [scan,hx,hy] using (edge (by simpa only [scan,hx,hy] using colors.symm)).symm

end SlantedGrid

namespace SlantedMonitor

variable {C B : Type} [Fintype B] [DecidableEq B]
variable (zero : B) (left : B → Prop) (link : C → C → B → B → Prop)

def Local {n : ℕ} (c : Fin (n+1) → C) (b : Fin (n+1) → B) : Prop :=
  left (b 0) ∧ ∀ i : Fin n, link (c i.castSucc) (c i.succ) (b i.castSucc) (b i.succ)

def May {n : ℕ} (c : Fin (n+1) → C) (v : B) : Prop :=
  ∃ b : Fin (n+1) → B, Local left link c b ∧ b (Fin.last n) = v ∧ ∃ i, b i ≠ zero

variable [DecidablePred left] [∀ c d u v, Decidable (link c d u v)]

def init : Finset B := Finset.univ.filter (fun v => left v ∧ v ≠ zero)

def step (a b : C) (s : Finset B) : Finset B := Finset.univ.filter fun v =>
  (v ≠ zero ∧ link a b zero v) ∨ ∃ u ∈ s, link a b u v

def states : (n : ℕ) → (Fin (n+1) → C) → Finset B
  | 0, _ => init zero left
  | n+1, c => step zero link (c (Fin.last n).castSucc) (c (Fin.last (n+1)))
      (states n (fun i => c i.castSucc))

omit [Fintype B] [DecidableEq B] [DecidablePred left] [∀ c d u v, Decidable (link c d u v)] in
theorem local_step {n : ℕ} {c : Fin (n+2) → C} {b : Fin (n+2) → B} :
    Local left link c b ↔ Local left link (fun i : Fin (n+1) => c i.castSucc)
      (fun i : Fin (n+1) => b i.castSucc) ∧
      link (c (Fin.last n).castSucc) (c (Fin.last (n+1)))
        (b (Fin.last n).castSucc) (b (Fin.last (n+1))) := by
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨⟨h,fun i => h' i.castSucc⟩,h' (Fin.last n)⟩
  · rintro ⟨⟨h,h'⟩,he⟩
    refine ⟨h,?_⟩
    intro i
    cases i using Fin.lastCases with
    | cast i => exact h' i
    | last => exact he

theorem states_correct (hl : left zero) (hz : ∀ a b, link a b zero zero)
    (n : ℕ) (c : Fin (n+1) → C) (v : B) :
    v ∈ states zero left link n c ↔ May zero left link c v := by
  induction n generalizing v with
  | zero =>
    simp only [states,init,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨hc,hv⟩
      exact ⟨fun _ => v,⟨hc,fun i => Fin.elim0 i⟩,rfl,0,hv⟩
    · rintro ⟨b,⟨h,_⟩,rfl,i,hv⟩
      have ei : i = 0 := Fin.ext (by omega)
      subst i
      exact ⟨h,hv⟩
  | succ n ih =>
    simp only [states,step,Finset.mem_filter,Finset.mem_univ,true_and]
    let p : Fin (n+1) → C := fun i => c i.castSucc
    constructor
    · rintro (⟨hv,he⟩ | ⟨u,hs,he⟩)
      · let b : Fin (n+2) → B := Fin.lastCases v (fun _ => zero)
        refine ⟨b,(local_step left link).2 ?_,by simp [b],Fin.last (n+1),by simpa [b] using hv⟩
        constructor
        · have eqb : (fun i : Fin (n+1) => b i.castSucc) = fun _ => zero := by
            funext i
            simp [b]
          rw [eqb]
          exact ⟨hl,fun i => hz (p i.castSucc) (p i.succ)⟩
        · simpa [b] using he
      · obtain ⟨a,ha,hend,i,hi⟩ := (ih p u).1 hs
        let b : Fin (n+2) → B := Fin.lastCases v a
        refine ⟨b,(local_step left link).2 ?_,by simp [b],i.castSucc,by simpa [b] using hi⟩
        simpa [b,hend,p] using And.intro ha he
    · rintro ⟨b,hb,hend,i,hi⟩
      obtain ⟨hp,he⟩ := (local_step left link).1 hb
      rw [hend] at he
      by_cases h : ∃ k : Fin (n+1), b k.castSucc ≠ zero
      · exact Or.inr ⟨_,(ih p _).2 ⟨_,hp,rfl,h⟩,he⟩
      · have h' : ∀ k : Fin (n+1), b k.castSucc = zero := by simpa using h
        rw [h'] at he
        refine Or.inl ⟨?_,he⟩
        cases i using Fin.lastCases with
        | cast i => exact False.elim (hi (h' i))
        | last => simpa [hend] using hi

end SlantedMonitor

namespace SlantedGrid
open OMA.S_oeis_a165386 SlantedMonitor

abbrev BCol := Col Bool
abbrev CCol := Col (Fin 4)

def off : BCol := fun _ => false

def pinned (v : BCol) : Prop := v 0 = false ∧ v 2 = false

instance (v : BCol) : Decidable (pinned v) := by unfold pinned; infer_instance

instance (a b : CCol) (u v : BCol) : Decidable (across a b u v) := by
  unfold across
  infer_instance

def unscan {n : ℕ} {α : Type} (w : Fin n → Col α) : Cell n → α := fun v => w v.2 v.1

private theorem root_pinned {n : ℕ} (hn : 2 ≤ n+1) (b : Cell (n+1) → Bool) :
    (∀ c, b (root (n+1) hn c) = false) ↔
    pinned (scan b 0) ∧ pinned (scan b (Fin.last n)) := by
  constructor
  · intro h; exact ⟨⟨h 0,h 2⟩,h 1,h 3⟩
  · rintro ⟨hl,hr⟩ c
    fin_cases c
    · exact hl.1
    · exact hr.1
    · exact hl.2
    · exact hr.2

def safe (s : Finset BCol) : Prop := ∀ v ∈ s, ¬ pinned v

theorem connected_iff_safe {n : ℕ} (hn : 2 ≤ n+1) (f : Grid (n+1))
    (hf : CornersOK f) : (∀ c, ClassConnected f c) ↔
      safe (states off pinned across n (scan f)) := by
  rw [connected_iff_bits hn f hf]
  have corr := states_correct off pinned across (by decide) (fun a b => by
    intro i j _ _
    rfl) n (scan f)
  constructor
  · intro h v hv hp
    obtain ⟨b,⟨hl,hedge⟩,hend,i,hi⟩ := (corr v).1 hv
    have had : Respect f (unscan b) := (respect_iff_across ..).2 hedge
    have hpin : ∀ c, unscan b (root _ hn c) = false :=
      (root_pinned hn _).2 ⟨hl,show pinned (b (Fin.last n)) from hend.symm ▸ hp⟩
    exact hi (funext fun j => h (unscan b) had hpin (j,i))
  · intro h b hb hp z
    obtain ⟨hl,hr⟩ := (root_pinned hn b).1 hp
    by_contra hv
    have bad : May off pinned across (scan f) (scan b (Fin.last n)) :=
      ⟨scan b,⟨hl,(respect_iff_across ..).1 hb⟩,rfl,z.2,fun e => hv (congrFun e z.1)⟩
    exact h _ ((corr _).2 bad) hr

def firstOK (a : CCol) : Prop := a 0 = 0 ∧ a 2 = 2

def lastOK (a : CCol) : Prop := a 0 = 1 ∧ a 2 = 3

theorem corners_iff {n : ℕ} (f : Grid (n+1)) :
    CornersOK f ↔ firstOK (scan f 0) ∧ lastOK (scan f (Fin.last n)) := by
  constructor
  · intro h
    exact ⟨⟨(h (0,0)).1 rfl rfl,(h (2,0)).2.2.1 rfl rfl⟩,
      (h (0,Fin.last n)).2.1 rfl rfl,(h (2,Fin.last n)).2.2.2 rfl rfl⟩
  · rintro ⟨hf,hl⟩ ⟨r,i⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro hr hi; dsimp only at hr hi; subst r; have t : i = 0 := Fin.ext hi; subst i; exact hf.1
    · intro hr hi; dsimp only at hr hi; subst r; have t : i = Fin.last n := Fin.ext hi; subst i; exact hl.1
    · intro hr hi; dsimp only at hr hi; subst r; have t : i = 0 := Fin.ext hi; subst i; exact hf.2
    · intro hr hi; dsimp only at hr hi; subst r; have t : i = Fin.last n := Fin.ext hi; subst i; exact hl.2

def counts {n : ℕ} (w : Fin (n+1) → CCol) : Prop :=
  firstOK (w 0) ∧ lastOK (w (Fin.last n)) ∧ safe (states off pinned across n w)

theorem isCounted_iff {n : ℕ} (hn : 2 ≤ n+1) (f : Grid (n+1)) :
    IsCounted f ↔ counts (scan f) := by
  constructor
  · rintro ⟨hc,hf⟩
    exact ⟨((corners_iff f).1 hf).1,((corners_iff f).1 hf).2,(connected_iff_safe hn f hf).1 hc⟩
  · rintro ⟨hl,hr,hs⟩
    have hf := (corners_iff f).2 ⟨hl,hr⟩
    exact ⟨(connected_iff_safe hn f hf).2 hs,hf⟩

end SlantedGrid

namespace SlantedGrid
open OMA.S_oeis_a165386 SlantedMonitor

abbrev State := CCol × Finset BCol

def start (c : CCol) : State := (c,init off pinned)

def advance (s : State) (c : CCol) : State := (c,step off across s.1 c s.2)

def accept (s : State) : Prop := lastOK s.1 ∧ safe s.2

def run : (n : ℕ) → State → (Fin n → CCol) → State
  | 0, s, _ => s
  | n+1, s, w => run n (advance s (w 0)) (fun i => w i.succ)

private theorem run_last (n : ℕ) (s : State) (w : Fin (n+1) → CCol) :
    run (n+1) s w = advance (run n s (fun i => w i.castSucc)) (w (Fin.last n)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih (advance s (w 0)) (fun i => w i.succ)

theorem run_states (n : ℕ) (w : Fin (n+1) → CCol) :
    run n (start (w 0)) (fun i => w i.succ) = (w (Fin.last n), states off pinned across n w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_last]
    change advance (run n (start (w 0)) (fun i => w i.succ.castSucc)) _ = _
    exact congrArg (fun s => advance s (w (Fin.last (n+1)))) (ih (fun i => w i.castSucc))

noncomputable section
open Classical

def ways (n : ℕ) (s : State) : ℕ :=
  Fintype.card {w : Fin n → CCol // accept (run n s w)}

theorem ways_zero (s : State) : ways 0 s = if accept s then 1 else 0 := by
  by_cases h : accept s
  · simp only [h,if_true]
    let e : {w : Fin 0 → CCol // accept (run 0 s w)} ≃ Unit := {
      toFun := fun _ => ()
      invFun := fun _ => ⟨Fin.elim0,h⟩
      left_inv := fun x => by apply Subtype.ext; funext i; exact Fin.elim0 i
      right_inv := fun _ => rfl }
    simpa [ways] using Fintype.card_congr e
  · simp only [h,if_false]
    let : IsEmpty {w : Fin 0 → CCol // accept (run 0 s w)} := ⟨fun w => h w.property⟩
    exact Fintype.card_eq_zero

theorem ways_succ (n : ℕ) (s : State) :
    ways (n+1) s = ∑ c : CCol, ways n (advance s c) := by
  let e : {w : Fin (n+1) → CCol // accept (run (n+1) s w)} ≃
      Σ c : CCol, {t : Fin n → CCol // accept (run n (advance s c) t)} := {
    toFun := fun w => ⟨w.val 0,fun i => w.val i.succ,w.property⟩
    invFun := fun z => ⟨Fin.cons z.1 z.2.val,by simpa [run] using z.2.property⟩
    left_inv := fun w => by
      apply Subtype.ext
      funext i
      cases i using Fin.cases <;> rfl
    right_inv := fun z => by rcases z with ⟨_,⟨_,_⟩⟩; rfl }
  simpa [ways,Fintype.card_sigma] using Fintype.card_congr e

theorem total_eq (n : ℕ) (hn : 2 ≤ n+1) :
    a (n+1) = ∑ c : {c : CCol // firstOK c}, ways n (start c.val) := by
  let e : {f : Grid (n+1) // IsCounted f} ≃
      Σ c : {c : CCol // firstOK c}, {w : Fin n → CCol // accept (run n (start c) w)} := {
    toFun := fun f => ⟨⟨scan f.val 0,((isCounted_iff hn f.val).1 f.property).1⟩,
      fun i => scan f.val i.succ,by
      rw [run_states]
      exact ((isCounted_iff hn f.val).1 f.property).2⟩
    invFun := fun z => ⟨unscan (Fin.cons z.1.val z.2.val),by
      let w : Fin (n+1) → CCol := Fin.cons z.1.val z.2.val
      have e := run_states n w
      change run n (start z.1.val) z.2.val = _ at e
      have hc := z.2.property
      rw [e] at hc
      exact (isCounted_iff hn _).2 ⟨z.1.property,hc.1,hc.2⟩⟩
    left_inv := fun f => by
      apply Subtype.ext
      funext p
      rcases p with ⟨r,i⟩
      cases i using Fin.cases <;> rfl
    right_inv := fun z => by rcases z with ⟨⟨c,h⟩,⟨w,hw⟩⟩; rfl }
  simpa [a,ways,Fintype.card_sigma] using Fintype.card_congr e

theorem ways_dead {s : State} (hs : off ∈ s.2) (n : ℕ) : ways n s = 0 := by
  induction n generalizing s with
  | zero =>
    rw [ways_zero,if_neg (fun h => h.2 off hs (by decide))]
  | succ n ih =>
    rw [ways_succ]
    apply Finset.sum_eq_zero
    intro c _
    apply ih
    simp only [advance,step,Finset.mem_filter,Finset.mem_univ,true_and]
    exact Or.inr ⟨off,hs,fun _ _ _ _ => rfl⟩

end
end SlantedGrid

namespace SlantedGrid
open SlantedMonitor

def ends (i : Fin 5) : Fin 3 × Fin 3 :=
  match i.val with
  | 0 => (0,0)
  | 1 => (1,0)
  | 2 => (1,1)
  | 3 => (2,1)
  | _ => (2,2)

private theorem edge_iff : ∀ i j : Fin 3, (i=j ∨ i.val=j.val+1) ↔
    ∃ k : Fin 5, ends k = (i,j) := by decide +kernel

abbrev Pat := Fin 5 → Bool
def pattern (a b : CCol) : Pat := fun k => decide (a (ends k).1 = b (ends k).2)

def respects (p : Pat) (u v : BCol) : Prop := ∀ k, p k = true → u (ends k).1 = v (ends k).2

instance (p : Pat) (u v : BCol) : Decidable (respects p u v) := by unfold respects; infer_instance

theorem pattern_iff (a b : CCol) (u v : BCol) :
    across a b u v ↔ respects (pattern a b) u v := by
  constructor
  · intro h k e
    exact h _ _ ((edge_iff ..).2 ⟨k,rfl⟩) (of_decide_eq_true e)
  · intro h i j he hc
    obtain ⟨k,hk⟩ := (edge_iff ..).1 he
    have h' := h k
    simpa only [pattern,hk,decide_eq_true_eq,Prod.fst,Prod.snd,hc,true_implies] using h'

def move (p : Pat) (s : Finset BCol) : Finset BCol := Finset.univ.filter fun v =>
  (v ≠ off ∧ respects p off v) ∨ ∃ u ∈ s, respects p u v

theorem move_eq (a b : CCol) (s : Finset BCol) :
    step off across a b s = move (pattern a b) s := by
  ext v
  simp [step,move,pattern_iff]

def bitcol (i : Fin 8) : BCol := fun r => i.val.testBit r.val
def bitpat (i : Fin 32) : Pat := fun r => i.val.testBit r.val
def colorcol (i : Fin 64) : CCol := fun r => ⟨(i.val / 4 ^ r.val)%4,by omega⟩
def mask (k : ℕ) : Finset BCol := (Finset.univ.filter fun i : Fin 8 => k.testBit i.val).image bitcol

def patCode (p : Pat) : Fin 32 := ⟨(p 0).toNat + 2*(p 1).toNat + 4*(p 2).toNat +
    8*(p 3).toNat + 16*(p 4).toNat, by
      have : ∀ p : Pat, (p 0).toNat + 2*(p 1).toNat + 4*(p 2).toNat +
        8*(p 3).toNat + 16*(p 4).toNat < 32 := by decide +kernel
      exact this p⟩

theorem bitpat_code : ∀ p : Pat, bitpat (patCode p) = p := by decide +kernel

def colorCode (c : CCol) : Fin 64 :=
  ⟨(c 0).val+4*(c 1).val+16*(c 2).val,by have := (c 0).isLt; have := (c 1).isLt; have := (c 2).isLt; omega⟩

def colorEquiv : Fin 64 ≃ CCol where
  toFun := colorcol
  invFun := colorCode
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem init_mask : init off pinned = mask 4 := by decide +kernel

end SlantedGrid

namespace SlantedGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
def masks : Array ℕ := #[0,2,4,8,14,16,50,64,84,128,152,164,194,254]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
def moves : Array ℕ := #[254,84,84,84,50,16,16,16,50,16,16,16,50,16,16,16,14,4,4,4,2,0,0,0,2,0,0,0,2,0,0,0,255,254,85,84,51,50,17,16,
  51,50,17,16,51,50,17,16,15,14,5,4,3,2,1,0,3,2,1,0,3,2,1,0,255,85,254,84,254,84,152,16,51,17,50,16,50,16,16,16,
  15,5,14,4,14,4,8,0,3,1,2,0,2,0,0,0,255,254,254,254,254,152,152,152,51,50,50,50,50,16,16,16,15,14,14,14,14,8,8,8,
  3,2,2,2,2,0,0,0,255,255,255,254,255,254,153,152,51,51,51,50,51,50,17,16,15,15,15,14,15,14,9,8,3,3,3,2,3,2,1,0,
  255,85,85,85,51,17,17,17,254,84,84,84,50,16,16,16,254,84,84,84,50,16,16,16,194,64,64,64,2,0,0,0,255,255,85,85,51,51,17,17,
  255,254,85,84,51,50,17,16,255,254,85,84,51,50,17,16,195,194,65,64,3,2,1,0,255,85,254,84,254,84,152,16,254,84,152,16,254,84,152,16,
  254,84,164,4,194,64,128,0,194,64,128,0,194,64,128,0,255,85,255,85,255,85,153,17,255,85,254,84,254,84,152,16,255,85,254,84,254,84,152,16,
  195,65,194,64,194,64,128,0,255,254,254,254,254,152,152,152,254,152,152,152,254,152,152,152,254,164,164,164,194,128,128,128,194,128,128,128,194,128,128,128,
  255,255,255,255,255,153,153,153,255,254,254,254,254,152,152,152,255,254,254,254,254,152,152,152,195,194,194,194,194,128,128,128,255,255,255,254,255,254,153,152,
  255,153,254,152,254,152,152,152,255,165,254,164,254,164,152,128,195,129,194,128,194,128,128,128,255,255,255,254,255,254,153,152,255,254,153,152,255,254,153,152,
  255,254,165,164,195,194,129,128,195,194,129,128,195,194,129,128,255,255,255,255,255,255,153,153,255,255,255,254,255,254,153,152,255,255,255,254,255,254,153,152,
  195,195,195,194,195,194,129,128]

def maskAt (m : Fin 14) := mask (masks[m.val]!)
def moved (m : Fin 14) (p : Fin 32) := moves[32*m.val+p.val]!
set_option maxHeartbeats 10000000 in
private theorem move_0 : ∀ p : Fin 32,
    move (bitpat p) (maskAt 0) = mask (moved 0 p) := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem move_1 : ∀ p : Fin 32,
    move (bitpat p) (maskAt 1) = mask (moved 1 p) := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem move_2 : ∀ p : Fin 32,
    move (bitpat p) (maskAt 2) = mask (moved 2 p) := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem move_3 : ∀ p : Fin 32,
    move (bitpat p) (maskAt 3) = mask (moved 3 p) := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem move_4 : ∀ p : Fin 32,
    move (bitpat p) (maskAt 4) = mask (moved 4 p) := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem move_5 : ∀ p : Fin 32,
    move (bitpat p) (maskAt 5) = mask (moved 5 p) := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem move_6 : ∀ p : Fin 32,
    move (bitpat p) (maskAt 6) = mask (moved 6 p) := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem move_7 : ∀ p : Fin 32,
    move (bitpat p) (maskAt 7) = mask (moved 7 p) := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem move_8 : ∀ p : Fin 32,
    move (bitpat p) (maskAt 8) = mask (moved 8 p) := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem move_9 : ∀ p : Fin 32,
    move (bitpat p) (maskAt 9) = mask (moved 9 p) := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem move_10 : ∀ p : Fin 32,
    move (bitpat p) (maskAt 10) = mask (moved 10 p) := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem move_11 : ∀ p : Fin 32,
    move (bitpat p) (maskAt 11) = mask (moved 11 p) := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem move_12 : ∀ p : Fin 32,
    move (bitpat p) (maskAt 12) = mask (moved 12 p) := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem move_13 : ∀ p : Fin 32,
    move (bitpat p) (maskAt 13) = mask (moved 13 p) := by decide +kernel
theorem move_lookup (m : Fin 14) (p : Fin 32) :
    move (bitpat p) (maskAt m) = mask (moved m p) := by
  fin_cases m
  · exact move_0 p
  · exact move_1 p
  · exact move_2 p
  · exact move_3 p
  · exact move_4 p
  · exact move_5 p
  · exact move_6 p
  · exact move_7 p
  · exact move_8 p
  · exact move_9 p
  · exact move_10 p
  · exact move_11 p
  · exact move_12 p
  · exact move_13 p

end SlantedGrid

namespace SlantedFast

def C : ℕ := 0x30812e9a2a8fa8a17aef7cfa80069a759468238c2881840c288100aeaa682abaa9a0f38d30b28920718513cb3ce2ca2001c63081030802453491413fbfebbffbdf3beb9e2fbadb3eba6896080ffabea9638a1695283081da6796955d679a591f6da6585d6554cb08a04903860808c3882841cf2c638a18134913cb2892050c2040fef7cffbbeaeaea79b68e2caf79df6d6da679a57595d654d247185f38d33cb1c288e286071851349140c2040c2040b28920
def M : ℕ := 0x444bbb93a338bbba3a8abbbcddadadab8bb9ccc7addd8444244424442cdd6414dd6dddd6c4dddcd9a78ccc7ddd8ddd88222888d64141116d66668887a9dddd8dddd8ccc78888888877dcdcdc6666665666dddd8d1110a3aad65410d65d65d6dda41443d6ddad6dda858ddd504440858ddd5858ddd52222
def Masks : ℕ := 0xfec2a49880544032100e08040200
def Moves : ℕ := 0x8081c2c3c2c3c3c39899fefffeffffff9899fefffeffffff9999ffffffffffff8081c2c38081c2c38081c2c3a4a5feff9899feff9899feff9899fefffeffffff808080c280c281c38098a4fea4fea5ff989898fe98fe99ff9899fefffeffffff808080c2c2c2c2c3989898fefefefeff989898fefefefeff999999ffffffffff808080c2808080c2808080c2a4a4a4fe989898fe989898fe989898fefefefeff008040c240c241c3109854fe54fe55ff109854fe54fe55ff119955ff55ff55ff008040c2008040c2008040c204a454fe109854fe109854fe109854fe54fe55ff000102034041c2c3101132335455feff101132335455feff111133335555ffff00000002404040c210101032545454fe10101032545454fe11111133555555ff000102030203030308090e0f0e0f0f0f10113233323333339899fefffeffffff00000002020202030808080e0e0e0e0f1010103232323233989898fefefefeff00000002000201030008040e040e050f1010103210321133109854fe54fe55ff00010203000102030001020304050e0f1011323310113233101132335455feff0000000200000002000000020404040e101010321010103210101032545454fe
def Seams : ℕ := 0xff39c9c2109c2109c2107b18c1800018000180007b18c1800018000180007b18c180001800018000f779c9461094610946107358c1040010400104007358c1040010400104007358c104001040010400f73bc942309423094230731ac100201002010020731ac100201002010020731ac100201002010020f739d9421194211942117318d1000110001100017318d1000110001100017318d100011000110001ceb18ada948ca108ca104a9082988408800088004a9082988408800088004a908298840880008800c6f18a5e9484e1084e1042d0821c8400c0000c0042d0821c8400c0000c0042d0821c8400c0000c00c6b38a5ab484a3084a3042928218a4008200082042928218a4008200082042928218a40082000820c6b19a5a9584a1184a11429092188500801008014290921885008010080142909218850080100801ce3588c250ad2d48c2504a14808040290c4080404a14808040290c4080404a14808040290c408040c675884650a56d4846504254800440214c4004404254800440214c4004404254800440214c400440c637884270a52f4842704216800060210e4000604216800060210e4000604216800060210e400060c635984251a52d5842514214900041210c5000414214900041210c5000414214900041210c500041ce31a8c2128c212ad2964a10a0800208002290864a10a0800208002290864a10a080020800229086c671a8461284612a56964250a0040200402214864250a0040200402214864250a004020040221486c633a8423284232a52b64212a0002200022210a64212a0002200022210a64212a0002200022210a6c631b8421384213a52974210b0000300003210874210b0000300003210874210b000030000321087390845a1081800018000bd294de3189c2109c210390845a1081800018000390845a108180001800031484525081040010400b5694d671894610946103148452508104001040031484525081040010400310a4521281002010020b52b4d63389423094230310a4521281002010020310a452128100201002031085521091000110001b5295d631994211942113108552109100011000131085521091000110001088006b98c08800088008ca10efb9c8ca108ca10088006b98c0880008800088006b98c088000880000c0063d8c00c0000c0084e10e7f9c84e1084e1000c0063d8c00c0000c0000c0063d8c00c0000c0000820639ac008200082084a30e7bbc84a3084a3000820639ac008200082000820639ac0082000820008016398d008010080184a11e7b9d84a1184a11008016398d0080100801008016398d0080100801080404a148290c4080408c250ce358ad2d48c250080404a148290c408040080404a148290c4080400044042548214c40044084650c6758a56d4846500044042548214c4004400044042548214c4004400006042168210e40006084270c6378a52f4842700006042168210e4000600006042168210e4000600004142149210c50004184251c6359a52d5842510004142149210c5000410004142149210c500041080024a10a08002290868c212ce31a8c212ad296080024a10a0800229086080024a10a0800229086004024250a004022148684612c671a84612a5696004024250a0040221486004024250a0040221486000224212a00022210a684232c633a84232a52b6000224212a00022210a6000224212a00022210a6000034210b000032108784213c631b84213a5297000034210b0000321087000034210b000032108739084180005a1081800039084180005a10818000bd2949c210de3189c21039084180005a108180003148410400525081040031484104005250810400b569494610d67189461031484104005250810400310a4100205212810020310a4100205212810020b52b494230d633894230310a41002052128100203108510001521091000131085100015210910001b529594211d6319942113108510001521091000108800298844a9080880008800298844a908088008ca10ada94ceb188ca1008800298844a9080880000c0021c8442d0800c0000c0021c8442d0800c0084e10a5e94c6f1884e1000c0021c8442d0800c0000820218a4429280082000820218a4429280082084a30a5ab4c6b3884a3000820218a44292800820008012188542909008010080121885429090080184a11a5a95c6b1984a110080121885429090080108040080406b1cc0804008040080406b1cc080408c2508c250ef3dc8c25008040080406b1cc080400044000440635cc004400044000440635cc004408465084650e77dc846500044000440635cc004400006000060631ec000600006000060631ec000608427084270e73fc842700006000060631ec000600004100041631cd000410004100041631cd000418425184251e73dd842510004100041631cd0004108002080024a10a2908608002080024a10a290868c2128c212ce31aad29608002080024a10a2908600402004024250a2148600402004024250a214868461284612c671aa569600402004024250a2148600022000224212a210a600022000224212a210a68423284232c633aa52b600022000224212a210a600003000034210b2108700003000034210b210878421384213c631ba529700003000034210b210873908418000180005a1083908418000180005a1083908418000180005a108bd2949c2109c210de318314841040010400525083148410400104005250831484104001040052508b56949461094610d6718310a4100201002052128310a4100201002052128310a4100201002052128b52b49423094230d6338310851000110001521093108510001100015210931085100011000152109b52959421194211d63190880029884088004a9080880029884088004a9080880029884088004a9088ca10ada948ca10ceb1800c0021c8400c0042d0800c0021c8400c0042d0800c0021c8400c0042d0884e10a5e9484e10c6f1800820218a4008204292800820218a4008204292800820218a4008204292884a30a5ab484a30c6b3800801218850080142909008012188500801429090080121885008014290984a11a5a9584a11c6b190804008040290c44a1480804008040290c44a1480804008040290c44a1488c2508c250ad2d4ce3580044000440214c4425480044000440214c4425480044000440214c4425488465084650a56d4c67580006000060210e4421680006000060210e4421680006000060210e4421688427084270a52f4c63780004100041210c5421490004100041210c5421490004100041210c5421498425184251a52d5c63590800208002080026b18e0800208002080026b18e0800208002080026b18e8c2128c2128c212ef39e0040200402004026358e0040200402004026358e0040200402004026358e846128461284612e779e000220002200022631ae000220002200022631ae000220002200022631ae842328423284232e73be0000300003000036318f0000300003000036318f0000300003000036318f842138421384213e739f
def Next : ℕ := 0xeeeeeeb2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeb3eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeedeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeed4eeeeeeeeeeeeeeeeeeeeeeeeeeeeeed2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeed0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeea2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeea1eeeeeeeeeeeeeeeeeeeeeeeeeeeeeea3eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeebeeeeeeeeee3deeee96eeeeeeeeeeeeeeeeeeeeee9dea90b3c9eeeeee72eeeeee5beeeeeeee37eeee6deeeeeeeeeeeeeeeeeeeeeeee34eeee4aeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee94eeee2eeeeeeeeeeeeeeeee90eeeeeec7ee72e975a1eeee57eeeeeeeeeeeeee6beeee24eeeeeeeeeeeeeeeeeeeeeeee48eeee1feeeeeeeeeeeeeeeeeeeeeeeeeed4eeeeeeeeee19eeeeeeeeeeb3eeeeeed6eeeeeea15be857d1eeeeeeeeeeeeeed0eeeeeeeeee0deeeeeeeeeeeeeeeeeed5eeeeeeeeee06eeeeee3deeee96de94d4ee2eeeeeee19eeee92ea90b3c9e7c7d672e970a15be857a9ee37eeee6dda6bd0ee24eeeeee0deeeeee34eeee4ac548d5ee1feeeeee06eeee413d31b296eeeeee2feeeeee55eeeeee9d9190b3c4eeeeee72eeeeee52eeeeee3f3727ac6deeeeee25eeeeee4eeeeeeee6bfbeedbceeeeeeb8eeeeee45eeeeeeeeeeeeee96de94d4eeeeeeeeeeeeeeeeee91eeeec9e7c7d6ee71eeeeee59eeeeeeeeeeee6dda6bd0eeeeeeeeeeeeeeeeeeeeeeee4ac548d5eeeeeeeeeeeeeeeeee3deeee96de94d4ee2eeeeeee54eeeeee91eeeec4e5c2d2ee71eeeeee51eeeeee37eeee6dda6bd0ee24eeeeee4deeeeeebfeeeebce4baeceeb7eeeeee44eeeeeeee31eeeeee94ee2f2e2da2eeee53eeeeee90eeeeeec2ee727175a1eeee50eeeeee27eeeeee6bee252423a3eeee4ceeeeeebeeeeeeebaeeb8b7e3ebeeee43eeee9ceeee963b94d4ee79eeeeee65eeeeee9beeeeeeeeeeeeeeeeeeeeeeeeeeeeee77eeeeeeeeeeeeeeeeeeeeeeeeeeeeee5feeeeeeeeeeeeeeeeeeeeeeeeeeeeee99eeeee1de94d4ee2eeeeeee19eeeeee91eeeec4eeeeeeeeeeeeeeeeeeeeeeee37eeee6deeeeeeeeeeeeeeeeeeeeeeee34eeee4aeeeeeeeeeeeeeeeeeeeeeeeeee98eeeeee94eee02e2da2eeee18eeeeee90eeeeeeeeee72eeeeeeeeeeeeeeeeee27eeeeeeeeee25eeeeeeeeeeeeeeeeee22eeeeeeeeee20eeeeeeeeeeeeeeeeeeeeb4eeeeeed4eeeeeea2df1918d3eeeeeeb3eeeeeeeeeeeeeeee5beeeeeeeeeeeeaceeeeeeeeeeeeeeee0eeeeeeeeeeeeea7eeeeeeeeeeeeeeee07eeeeeeee99eeee96de94d4ee2eeeeeee19eeeeee91eeeeeeeeeeeeeeeeeeeeeeeeeeeeee37eeeeeeeeeeeeeeeeeeeeeeeeeeeeee34eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeb2eeeeeeb1eeeeeea21a1918d3eeeeeeb0eeeeeeafeeeeeea4151413ddeeeeeeaceeeeeeabeeeeeea30e0d0ccfeeeeeea7eeeeeea6eeeeee9f070605dceeeeeeeeeeeeeeeeeeeeeeee1a1918d3eeeeeeeeeeeeeeeeeeeeeeee5b5957d1eeeeeeeeeeeeeeeeeeeeeeee0e0d0ccfeeeeeea7eeeeeed5eeeeee9f5a5856caeeeeeeeeeeeeeeeeee79eeeeeeeeeeeeeeeeeeeeeeeeeeeeee78eeeeeeeeeeeeee77eeee6d356bd0ee76eeeeee61eeeeeeeeeeeeeeeeeeeeee5eeeeeeeeeeeeeeeeeeeeeeeeeeeeeee2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeee71eeeeeeeeeeeeee37eeee6dda6bd0ee68eeeeee0deeeeeeeeeeeeeeeeeeeeee1feeeeeeeeeeeeeeee31eeeeeeeeee2feeeeeeeeeeeeeeeeee90eeeeeeeeee72eeeeeeeeeeeeee3f37d9ac6deeeeee69eeeeee0eeeeeeeeeee22eeeeeeeeee20eeeeeeeeeeeeeeeeeeeeeeeeee94eeee2eeeeeeeeeeeeeeeeeeeeeeeeec2eeee71eeeeeeeeeeeeee37eeee6ddad8d0ee68eeeeee0deeeeeeeeeeeeeeee48eeee1feeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeea2eeee18eeeeeeeeeeeeeeeeeeeeeeeea1eeee57eeeeeeeeaceeeeeed0eeeeeea00e0dd7cfeeeeeeeeeeeeeeeeeeeeee9feeee05eeeeeeeeeeeeeeeed4eeeeeeeeeeeeeeeeeeeeeeb3eeeeeed6eeeeeea1eeeeeea9eeeeeeeeeeeeeed0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeed5eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeed5eeeeeeeeeeeeeeeeeeeeeeeeeeeeeed4eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeb4eeeeeed4eeeeeea21a1918d3eeeeeeb3eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaceeeeeeeeeeeeeeeeeeeeeeeeeeeeeea7eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeed4eeeeeeeeeeeeeeeeeeeeeeeeeeeeeed6eeeeeeeeeeeeeeeeeeeeeeeeeeeeeed0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeed5eeeeeeeeeeeeeeeeeeeeeeeeeeeeeed4eeeeeeeeeeeeeeeeeeeeeeb3eeeeeed6eeeeeea15b5957d1eeeeeeeeeeeeeed0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeed5eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeed0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeea2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeea1eeeeeeeeeeeeeeaceeeeeed0eeeeeea00e0d0ccfeeeeeeeeeeeeeeeeeeeeee9feeeeeeeeeeeeeeb2eeeeeeeeeeeeeeee1aeeeeeeeeeeeeb3eeeeeeeeeeeeeeee5beeeeeeeeeeeeaceeeeeeeeeeeeeeee0eeeeeee3e3422ce4aeeeeee20eeeeee5aeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee65eeeeeeeeeeeeeeeeeeeeeeeeeeeeee63eeeeeeeeeeeeeeeeeeeeeeeeeeeeee61eeeeee5feeee4a3248d5ee5eeeeeee5deeeeeeeeeeeeeeeeeed4eeeeeeeeee19eeeeeeeeeeeeeeeeeed2eeeeeeeeee59eeeeeeeeeeeeeeeeeed0eeeeeeeeee0deeeeee34eeee4ac548ccee1feeeeee58eeeeeeeeeeeeeeeeeeeeeeeeeea2eeee18eeeeeeeeeeeeeeeeeeeeeeeea1eeee57eeeeeeeeeeeeeeeeeeeeeeeea3eeee0ceeeeee22eeeeee48ee201f1ecbeeee56eeeeeeeeb2eeeeeed4eeeeeea21a1918d3eeeeeeb3eeeeeed2eeeeeea15b5957d1eeeeeeaceeeeeed0eeeeeea30e0d0ccf4b3422ce4a4948cc201f46cb5a5856caeeeeeeee96eeeeeeeeeeeeeeeeeeeeee92eeeeeec9eeeeee72eeeeee5beeeeeeeeeeeeee6deeeeeeeeeeeeeeeeeeeeeeeeeeeeee4aeeeeeeeeeeeeeeeeeeeeeeee3deeeeeedeeeeeee2eeeeeee19eeeeeeeaeeeeeee7eeeeeee9eeeeeee8eeeeee37eeeeeedaeeeeee24eeeeee0deeeeee34eeeeeec5eeeeee1feeeeee06eeeeeeeeeeeeeeee94eeeeeeeeeeeeeeeeeeeeee90eeeeeec7eeeeee70eeeeee57eeeeeeeeeeeeee6beeeeeeeeeeeeeeeeeeeeeeeeeeeeee48eeeeeeeeeeeeeeeeeeee3deeee96de9493ee2eeeeeee19eeee92ea908fc9e7c7c672e9706f5be85762ee37eeee6dda6b6aee24eeeeee0deeeeee34eeee4ac54847ee1feeeeee06eeeeeeeeeeeeeeeeeeeeeeeeeeeeee19eeeeeeeeeeeeeeeeeeeeeeeeeeeeee59eeeeeeeeeeeeeeeeeeeeeeeeeeeeee0deeeeee34eeee4ac548d5ee1feeeeee58eeeeeeeeeeee96eeeeeeeeeeeeeeeeeeeeeeeeeeeeeec9eeeeeeeeeeeeeeeeeeeeeeeeeeeeee6deeeeeeeeeeeeeeeeeeeeeeeeeeeeee4aeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeedeeeeeeeeeeeeeeeeeeeeeee91eeeeeee7eeeeee71eeeeee59eeeeeeeeeeeeeedaeeeeeeeeeeeeeeeeeeeeeeeeeeeeeec5eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee94eeeeeeeeeeeeeeeeeeeeeeeeeeeeeec7eeeeeeeeeeeeeeeeeeeeeeeeeeeeee6beeeeeeeeeeeeeeeeeeeeeeeeeeeeee48eeeeeeeeeeeeeeeeeeeeeeeeee96de9493eeeeeeeeeeeeeeeeee91eeeec9e7c7c6ee71eeeeee59eeeeeeeeeeee6dda6b6aeeeeeeeeeeeeeeeeeeeeeeee4ac54847eeeeeeeeeeeeeeee41eeeeee96eeeeee2feeeeee55eeeeee9deeeeeec4eeeeee72eeeeee52eeeeee3feeeeee6deeeeee25eeeeee4eeeeeeee6eeeeeebceeeeeeb8eeeeee45eeeeeeee3deeeeeeeeeeeeeeeeeeeeeeeeeeeeee91eeeeeeeeeeeeeeeeeeeeeeeeeeeeee37eeeeeeeeeeeeeeeeeeeeeeeeeeeeeebfeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee31eeeeeeeeeeeeeeeeeeeeeeeeeeeeee90eeeeeeeeeeeeeeeeeeeeeeeeeeeeee27eeeeeeeeeeeeeeeeeeeeeeeeeeeeeebeeeeeeeeeeeeeeeeeeeeeeeeeee413d311d96eeeeee2feeeeee55eeeeee9d91908fc4eeeeee72eeeeee52eeeeee3f3727116deeeeee25eeeeee4eeeeeeee6bfbebdbceeeeeeb8eeeeee45eeeeeeeeeeeeee96eeeeeeeeeeeeeeeeeeeeeeeeeeeeeec4eeeeeeeeeeeeeeeeeeeeeeeeeeeeee6deeeeeeeeeeeeeeeeeeeeeeeeeeeeeebceeeeeeeeeeeeeeeeeeeeeeee3deeeeeedeeeeeee2eeeeeee54eeeeee91eeeeeee5eeeeee71eeeeee51eeeeee37eeeeeedaeeeeee24eeeeee4deeeeeebfeeeeeee4eeeeeeb7eeeeee44eeeeeeeeeeeeeeee94eeeeeeeeeeeeeeeeeeeeeeeeeeeeeec2eeeeeeeeeeeeeeeeeeeeeeeeeeeeee6beeeeeeeeeeeeeeeeeeeeeeeeeeeeeebaeeeeeeeeeeeeeeeeeeee3deeee96de9493ee2eeeeeee54eeeeee91eeeec4e5c2c1ee71eeeeee51eeeeee37eeee6dda6b6aee24eeeeee4deeeeeebfeeeebce4bab9eeb7eeeeee44eeeeeeeeeeeeeeeeeeee2feeeeeeeeeeeeeeeeeeeeeeeeeeeeee72eeeeeeeeeeeeeeeeeeeeeeeeeeeeee25eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeb8eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeee71eeeeeeeeeeeeeeeeeeeeeeeeeeeeee24eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeb7eeeeeeeeeeeeeeee31eeeeee94eeeeee2deeeeee53eeeeee90eeeeeec2eeeeee75eeeeee50eeeeee27eeeeee6beeeeee23eeeeee4ceeeeeebeeeeeeebaeeeeeee3eeeeee43eeeeee31eeeeee94ee2f2e2d1beeee53eeeeee90eeeeeec2ee7271756feeee50eeeeee27eeeeee6bee2524230feeee4ceeeeeebeeeeeeebaeeb8b7e3b5eeee43eeeeeeeeb4eeeeeed4eeeeeea2eeeeeeaaeeeeeeb3eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaceeeeeeeeeeeeeeeeeeeeeeeeeeeeeea7eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeb3eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeb4eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeb3eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaceeeeeeeeeeeeeeeeeeeeeeeeeeeeeea7eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeb4eeeeeeb1eeeeeea2eeeeeeaaeeeeeeb3eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaceeeeeeeeeeeeeeeeeeeeeeeeeeeeeea7eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeb2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeb0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaceeeeeeeeeeeeeeeeeeeeeeeeeeeeeea7eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeb2eeeeeeb1eeeeeea2eeeeeeaaeeeeeeb0eeeeeeafeeeeeea4eeeeeeaeeeeeeeaceeeeeeabeeeeeea3eeeeeea8eeeeeea7eeeeeea6eeeeee9feeeeeeadeeeeeeb2eeeeeeb1eeeeeea2eeeeeed3eeeeeeb0eeeeeeafeeeeeea4eeeeeeddeeeeeeaceeeeeeabeeeeeea3eeeeeecfeeeeeea7eeeeeea6eeeeee9feeeeeedceeeeeeeeeeeeeeeeeeeeeeeeeeeeeed3eeeeeeeeeeeeeeeeeeeeeeeeeeeeeed1eeeeeeeeeeeeeeeeeeeeeeeeeeeeeecfeeeeeea7eeeeeed5eeeeee9feeeeeecaeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeea2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeea1eeeeeeeeeeeeeeaceeeeeeabeeeeeea0eeeeeea8eeeeeeeeeeeeeeeeeeeeee9feeeeeeeeeeeeeeb4eeeeeed4eeeeeea2eeeeeed3eeeeeeb3eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaceeeeeeeeeeeeeeeeeeeeeeeeeeeeeea7eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeed4eeeeeeeeeeeeeeeeeeeeeeb3eeeeeed6eeeeeea1eeeeeed1eeeeeeeeeeeeeed0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeed5eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeea2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeea1eeeeeeeeeeeeeeaceeeeeed0eeeeeea0eeeeeecfeeeeeeeeeeeeeeeeeeeeee9feeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeea7eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaeeeeeeeeeeeeeeeeeeeeeeeeeeeeeea9eeeeeeeeeeeeeeeeeeeeeeeeeeeeeea8eeeeeea7eeeeeea6eeeeee9feeeeeea5eeeeeeb2eeeeeed4eeeeeea2eeeeeed3eeeeeeb3eeeeeed2eeeeeea1eeeeeed1eeeeeeaceeeeeed0eeeeeea3eeeeeecfeeeeeeceeeeeeecceeeeeecbeeeeeecaeeeeeeeeeeeeeeeeeeeeeea2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeea4eeeeeeeeeeeeeeeeeeeeeeeeeeeeeea3eeeeeeeeeeeeeeeeeeeeeeeeeeeeee9feeeeeeeeeeeeeeeeeeeeeeeeeeeeeea2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeea1eeeeeeeeeeeeeeeeeeeeeeeeeeeeeea0eeeeeeeeeeeeeeeeeeeeeeeeeeeeee9feeeeeeeeeeeeeeeeeeeeeeeeeeeeeea2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeea1eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeea2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeea1eeeeeeeeeeeeeeaceeeeeed0eeeeeea0eeeeeea8eeeeeeeeeeeeeeeeeeeeee9feeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee9feeeeeeee9e9998b4e19594d4e02e73a2df1918aa9d9190b3c4eeeeee72eeeeee5beeeeee3f3727ac6deeeeee25eeeeee0eeeeeee3e3422a74aeeeeee20eeeeee07eeeeeeeeeeeeee96eeeeeeeeeeeeeeeeeeeeee9d9190b3c9eeeeee72eeeeee5beeeeeeeeeeeeee6deeeeeeeeeeeeeeeeeeeeeeeeeeeeee4aeeeeeeeeeeeeeeeeeeeeee9e9c98b4e1e294d4e07973a2df6518aa9d9b90b3c4eeeeee72eeeeee5beeeeee3f7727ac6deeeeee25eeeeee0eeeeeee3e5f22a74aeeeeee20eeeeee07eeeeeeeeeeeeee96eeeeeeeeeeeeeeeeeeeeee9d9b90b3c9eeeeee72eeeeee5beeeeeeeeeeeeee6deeeeeeeeeeeeeeeeeeeeeeeeeeeeee4aeeeeeeeeeeeeeeeeeeeeee9eeeeeeee1eeeeeee0eeeeeedfeeeeee9deeeeeec4eeeeee72eeeeee5beeeeee3feeeeee6deeeeee25eeeeee0eeeeeee3eeeeeee4aeeeeee20eeeeee07eeeeeeee99eeeeee95eeeeee2eeeeeee19eeeeee91eeeeeeeeeeeeeeeeeeeeeeeeeeeeee37eeeeeeeeeeeeeeeeeeeeeeeeeeeeee34eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee98eeeeee94eeeeee73eeeeee18eeeeee90eeeeeeeeeeeeeeeeeeeeeeeeeeeeee27eeeeeeeeeeeeeeeeeeeeeeeeeeeeee22eeeeeeeeeeeeeeeeeeeeeeeeee9e999897e1959493e02e731bdf1918649d91908fc4eeeeee72eeeeee5beeeeee3f3727116deeeeee25eeeeee0eeeeeee3e34220a4aeeeeee20eeeeee07eeeeeeeeeeeeee96eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee99eeeeeedeeeeeee2eeeeeee19eeeeee91eeeeeeeeeeeeeeeeeeeeeeeeeeeeee37eeeeeeeeeeeeeeeeeeeeeeeeeeeeee34eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee94eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee99eeee96de9493ee2eeeeeee19eeeeee91eeeeeeeeeeeeeeeeeeeeeeeeeeeeee37eeeeeeeeeeeeeeeeeeeeeeeeeeeeee34eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee96eeeeeeeeeeeeeeeeeeeeee9deeeeeec9eeeeee72eeeeee5beeeeeeeeeeeeee6deeeeeeeeeeeeeeeeeeeeeeeeeeeeee4aeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee91eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee90eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee96eeeeeeeeeeeeeeeeeeeeee9d91908fc9eeeeee72eeeeee5beeeeeeeeeeeeee6deeeeeeeeeeeeeeeeeeeeeeeeeeeeee4aeeeeeeeeeeeeeeeeeeeeee9e9c98b496eeeeee2feeeeee1aeeeeee9d9b90b3eeeeeeeeeeeeeeeeeeeeeeee3f7727aceeeeeeeeeeeeeeeeeeeeeeee3e5f22a7eeeeeeeeeeeeeeeeeeeeeeee418e31b23ceeeeee2feeeeee1aeeeeee408d2cb039eeeeee2aeeeeee15eeeeee3f7727ac36eeeeee25eeeeee0eeeeeee3e5f22a733eeeeee20eeeeee07eeeeeeeeee31eeeeee30ee2f792da2eeee18eeeeee2ceeeeee2bee2a8c28a4eeee13eeeeee27eeeeee26ee258a23a3eeee0ceeeeee22eeeeee21ee205e1e9feeee05eeeeeeeeb2eeeeeeb1eeeeeea21a6518d3eeeeeeb0eeeeeeafeeeeeea4158b13ddeeeeeeaceeeeeeabeeeeeea30e610ccfeeeeeea7eeeeeea6eeeeee9f078905dceeeeeeeeeeeeeeee2f792da2eeeeeeeeeeeeeeeeeeeeeeee727875a1eeeeeeeeeeee27eeeeee6bee697674a0eeee0ceeeeeeeeeeeeeeeeee205e1e9feeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee1a6518d3eeeeeeeeeeeeeeeeeeeeeeee5b6357d1eeeeeeeeeeeeeeeeeeeeeeee0e610ccfeeeeeea7eeeeeed5eeeeee9f5a5d56caeeeeeeeeeeeeeeeeeeeeeeee1a191817eeeeeeeeeeeeeeeeeeeeeeee5b59574feeeeeeeeeeeeeeeeeeeeeeee0e0d0c0beeeeee0aeeeeee47eeeeee085a5856429eeeeeee96eeeeee2feeeeee1aeeeeee9deeeeeeeeeeeeeeeeeeeeeeeeeeeeee3feeeeeeeeeeeeeeeeeeeeeeeeeeeeee3eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee9ceeeeee3beeeeee79eeeeee65eeeeee9beeeeeeeeeeeeeeeeeeeeeeeeeeeeee77eeeeeeeeeeeeeeeeeeeeeeeeeeeeee5feeeeeeeeeeeeeeeeeeeeeeeeeeee41eeeeee3ceeeeee2feeeeee1aeeeeee40eeeeee39eeeeee2aeeeeee15eeeeee3feeeeee36eeeeee25eeeeee0eeeeeee3eeeeeee33eeeeee20eeeeee07eeeeeeee8eeeeeee3beeeeee79eeeeee65eeeeee8deeeeee38eeeeee8ceeeeee8beeeeee77eeeeee35eeeeee8aeeeeee61eeeeee5feeeeee32eeeeee5eeeeeee89eeeeeeee31eeeeee30eeeeee2deeeeee18eeeeee2ceeeeee2beeeeee28eeeeee13eeeeee27eeeeee26eeeeee23eeeeee0ceeeeee22eeeeee21eeeeee1eeeeeee05ee87eeeeee3ceeeeee2feeeeee55eeeeee85eeeeee39eeeeee2aeeeeee82eeeeee6eeeeeee36eeeeee25eeeeee4eeeeeee4beeeeee33eeeeee20eeeeee7ceeeeeeee3deeeeee86eeeeee2eeeeeee54eeeeee3aeeeeee84eeeeee29eeeeee81eeeeee37eeeeee7feeeeee24eeeeee4deeeeee34eeeeee7deeeeee1feeeeee7beeeeeeee31eeeeee30eeeeee73eeeeee53eeeeee2ceeeeee2beeeeee83eeeeee80eeeeee27eeeeee26eeeeee7eeeeeee4ceeeeee22eeeeee21eeeeee46eeeeee7aeeeeeeeeeeeeeeeeeeee79eeeeeeeeeeeeeeeeeeeeeeeeeeeeee78eeeeeeeeeeeeee77eeeeee35eeeeee76eeeeee61eeeeeeeeeeeeeeeeeeeeee5eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee2deeeeeeeeeeeeeeeeeeeeeeeeeeeeee75eeeeeeeeeeeeee27eeeeee6beeeeee74eeeeee0ceeeeeeeeeeeeeeeeeeeeee1eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee65eeeeeeeeeeeeeeeeeeeeeeeeeeeeee63eeeeeeeeeeeeeeeeeeeeeeeeeeeeee61eeeeee5feeeeee32eeeeee5eeeeeee5deeeeeeeeeeeeeeeeeeeeeeeeeeee55eeeeeeeeeeeeeeeeeeeeeeeeeeeeee52eeeeeeeeeeeeeeeeeeeeeeeeeeeeee4eeeeeee4beeeeee4aeeeeee20eeeeee45eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee54eeeeeeeeeeeeeeeeeeeeeeeeeeeeee51eeeeeeeeeeeeeeeeeeeeeeeeeeeeee4deeeeee34eeeeee49eeeeee1feeeeee44eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee53eeeeeeeeeeeeeeeeeeeeeeeeeeeeee50eeeeeeeeeeeeeeeeeeeeeeeeeeeeee4ceeeeee22eeeeee48eeeeee46eeeeee43eeeeee98eeeeee94ee2f792da2eeee18eeeeee90eeeeeeeeeeeeeeeeeeeeeeeeeeeeee27eeeeeeeeeeeeeeeeeeeeeeeeeeeeee22eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee94eeeeeeeeeeeeeeeeeeeeee90eeeeeec7ee727875a1eeee57eeeeeeeeeeeeee6beeeeeeeeeeeeeeeeeeeeeeeeeeeeee48eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee2feeeeeeeeeeeeeeeeeeeeeeeeeeeeee72eeeeeeeeeeeeee3f7727ac6deeeeee69eeeeee0eeeeeeeeeeeeeeeeeeeeeee20eeeeeeeeeeeeeeeeee31eeeeee94ee2f792da2eeee18eeeeee90eeeeeec2ee727875a1eeee57ee6e77d9ac6ddbd8d0697674a00e61d7a8eeee22eeeeee48ee205e1e9feeee05eeeeeeeeeeeeee94eeeeeeeeeeeeeeeeeeeeee90eeeeeec7ee727175a1eeee57eeeeeeeeeeeeee6beeeeeeeeeeeeeeeeeeeeeeeeeeeeee48eeeeeeeeeeeeeeeeeeeeee31eeeeee94ee2f2e2da2eeee18eeeeee90eeeeeec2ee727175a1eeee57ee6e37d9ac6d6cd8d0696874a00e0dd7a8eeee22eeeeee48ee201f1e9feeee05eeeeee98eeeeee94eeeeee2deeeeee18eeeeee90eeeeeeeeeeeeeeeeeeeeeeeeeeeeee27eeeeeeeeeeeeeeeeeeeeeeeeeeeeee22eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee72eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee71eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee94eeeeeeeeeeeeeeeeeeeeee90eeeeeec7eeeeee75eeeeee57eeeeeeeeeeeeee6beeeeeeeeeeeeeeeeeeeeeeeeeeeeee48eeeeeeeeeeeeeeeeeeeeeeeeeeeeee94eeeeeeeeeeeeeeeeeeeeee90eeeeeec7ee7271756feeee57eeeeeeeeeeeeee6beeeeeeeeeeeeeeeeeeeeeeeeeeeeee48eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee2feeeeeeeeeeeeeeeeeeeeeeeeeeeeee72eeeeeeeeeeeeee3feeeeee6deeeeee69eeeeee0eeeeeeeeeeeeeeeeeeeeeee20eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee6deeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeee71eeeeeeeeeeeeee37eeeeeedaeeeeee68eeeeee0deeeeeeeeeeeeeeeeeeeeee1feeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee6beeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeee71eeeeeeeeeeeeee37eeee6dda6b6aee68eeeeee0deeeeeeeeeeeeeeeeeeeeee1feeeeeeeeeeeeeeeeeeeeeeeeeeee2feeeeeeeeeeeeeeeeeeeeeeeeeeeeee72eeeeeeeeeeeeee6eeeeeee6deeeeee69eeeeee0eeeeeeeeeeeeeeeeeeeeeee20eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeee71eeeeeeeeeeeeee37eeeeee6ceeeeee68eeeeee0deeeeeeeeeeeeeeeeeeeeee1feeeeeeeeeeeeeeee31eeeeee94eeeeee2deeeeee18eeeeee90eeeeeec2eeeeee75eeeeee57eeeeeed9eeeeeed8eeeeee74eeeeeed7eeeeee22eeeeee48eeeeee1eeeeeee05eeeeee31eeeeee94ee2f2e2d1beeee18eeeeee90eeeeeec2ee7271756feeee57ee6e37d9116d6cd86a696874660e0dd760eeee22eeeeee48ee201f1e08eeee05eeeeeeeeb4eeeeeed4eeeeeea21a6518d3eeeeeeb3eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaceeeeeeeeeeeeeeeeeeeeeeeeeeeeeea7eeeeeeeeeeeeeeeeeeeeeeeeeeeeee97eeeeee93eeeeee1b1a191817eeeeee8feeeeeeeeeeeeeeeeeeeeeeeeeeeeee11eeeeeeeeeeeeeeeeeeeeeeeeeeeeee0aeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeed4eeeeeeeeeeeeeeeeeeeeeeb3eeeeeed6eeeeeea15b6357d1eeeeeeeeeeeeeed0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeed5eeeeeeeeeeeeeeeeeeeeeeeeeeeeee93eeeeeeeeeeeeeeeeeeeeee8feeeeeec6eeeeee6f5b59574feeeeeeeeeeeeee6aeeeeeeeeeeeeeeeeeeeeeeeeeeeeee47eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeea2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeea1eeeeeeeeeeeeeeaceeeeeed0eeeeeea00e610ccfeeeeeeeeeeeeeeeeeeeeee9feeeeeeeeeeeeeeeeeeeeeeeeeeeeee1beeeeeeeeeeeeeeeeeeeeeeeeeeeeee6feeeeeeeeeeeeee11eeeeee6aeeeeee660e0d0c0beeeeeeeeeeeeeeeeeeeeee08eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee1aeeeeeeeeeeeeeeeeeeeeeeeeeeeeee5beeeeeeeeeeeeeeeeeeeeeeeeeeeeee0eeeeeee3e5f22a74aeeeeee20eeeeee5aeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee18eeeeeeeeeeeeeeeeeeeeeeeeeeeeee57eeeeeeeeeeeeeeeeeeeeeeeeeeeeee0ceeeeee22eeeeee48ee205e1e9feeee56eeeeeeeeb2eeeeeed4eeeeeea21a6518d3eeeeeeb3eeeeeed2eeeeeea15b6357d1eeeeeeaceeeeeed0eeeeeea30e610ccf4b5f22ce4acd48cc205e46cb5a5d56caeeeeee1deeeeee93eeeeee1b1a191817eeeeee8feeeeeec1eeeeee6f5b59574feeeeee11eeeeee6aeeeeee0f0e0d0c0b4b3422bd4a4948b9201f46b55a585642eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee5beeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee1aeeeeeeeeeeeeeeeeeeeeeeeeeeeeee5beeeeeeeeeeeeeeeeeeeeeeeeeeeeee0eeeeeee4beeeeee4aeeeeee20eeeeee5aeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee59eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee19eeeeeeeeeeeeeeeeeeeeeeeeeeeeee59eeeeeeeeeeeeeeeeeeeeeeeeeeeeee0deeeeee34eeeeee49eeeeee1feeeeee58eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee57eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee18eeeeeeeeeeeeeeeeeeeeeeeeeeeeee57eeeeeeeeeeeeeeeeeeeeeeeeeeeeee0ceeeeee22eeeeee48eeeeee46eeeeee56ee9aeeeeee96eeeeee2feeeeee55eeeeee92eeeeeeeeeeeeeeeeeeeeeeeeeeeeee6eeeeeeeeeeeeeeeeeeeeeeeeeeeeeee4beeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee99eeeeee95eeeeee2eeeeeee54eeeeee91eeeeeeeeeeeeeeeeeeeeeeeeeeeeee37eeeeeeeeeeeeeeeeeeeeeeeeeeeeee34eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee98eeeeee94eeeeee73eeeeee53eeeeee90eeeeeeeeeeeeeeeeeeeeeeeeeeeeee27eeeeeeeeeeeeeeeeeeeeeeeeeeeeee22eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee96eeeeeeeeeeeeeeeeeeeeee92eeeeeec9eeeeee72eeeeee52eeeeeeeeeeeeee6deeeeeeeeeeeeeeeeeeeeeeeeeeeeee4aeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee95eeeeeeeeeeeeeeeeeeeeee91eeeeeec8eeeeee71eeeeee51eeeeeeeeeeeeee6ceeeeeeeeeeeeeeeeeeeeeeeeeeeeee49eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee94eeeeeeeeeeeeeeeeeeeeee90eeeeeec7eeeeee70eeeeee50eeeeeeeeeeeeee6beeeeeeeeeeeeeeeeeeeeeeeeeeeeee48eeeeeeeeeeeeeeeeeeeeeeeeee96959493eeeeeeeeeeeeeeee9291908fc9c8c7c67271706f5251504feeeeeeee6d6c6b6aeeeeeeeeeeeeeeeeeeeeeeee4a494847eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee2feeeeeeeeeeeeeeeeeeeeeeeeeeeeee72eeeeeeeeeeeeee6eeeeeee6deeeeee69eeeeee4eeeeeeeeeeeeeeeeeeeeeee20eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeee71eeeeeeeeeeeeee37eeeeee6ceeeeee68eeeeee4deeeeeeeeeeeeeeeeeeeeee1feeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee73eeeeeeeeeeeeeeeeeeeeeeeeeeeeee70eeeeeeeeeeeeee27eeeeee6beeeeee67eeeeee4ceeeeeeeeeeeeeeeeeeeeee46eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee1aeeeeeeeeeeeeeeeeeeeeeeeeeeeeee5beeeeeeeeeeeeeeeeeeeeeeeeeeeeee0eeeeeee3eeeeeee4aeeeeee20eeeeee5aeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee4aeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee19eeeeeeeeeeeeeeeeeeeeeeeeeeeeee59eeeeeeeeeeeeeeeeeeeeeeeeeeeeee0deeeeee34eeeeeec5eeeeee1feeeeee58eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee48eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee19eeeeeeeeeeeeeeeeeeeeeeeeeeeeee59eeeeeeeeeeeeeeeeeeeeeeeeeeeeee0deeeeee34eeee4ac54847ee1feeeeee58eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee18eeeeeeeeeeeeeeeeeeeeeeeeeeeeee57eeeeeeeeeeeeeeeeeeeeeeeeeeeeee0ceeeeee22eeeeee48eeeeee1eeeeeee56ee87eeeeee96eeeeee2feeeeee55eeeeee92eeeeeec4eeeeee72eeeeee52eeeeee6eeeeeee6deeeeee25eeeeee4eeeeeeec0eeeeeebceeeeeeb8eeeeee45eeeeeeee3deeeeee95eeeeee2eeeeeee54eeeeee91eeeeeec3eeeeee71eeeeee51eeeeee37eeeeee6ceeeeee24eeeeee4deeeeeebfeeeeeebbeeeeeeb7eeeeee44eeeeeeee31eeeeee94eeeeee73eeeeee53eeeeee90eeeeeec2eeeeee70eeeeee50eeeeee27eeeeee6beeeeee7eeeeeee4ceeeeeebeeeeeeebaeeeeeeb6eeeeee43ee873d311d969594932f2e731b555453179291908fc4c3c2c17271706f5251504f6e3727116d6c6b6a25247e0f4e4d4c0bc0bfbebdbcbbbab9b8b7b6b5454443429e9998b496eeeeee2feeeeee1aeeeeee9d9190b3eeeeeeeeeeeeeeeeeeeeeeee3f3727aceeeeeeeeeeeeeeeeeeeeeeee3e3422a7eeeeeeeeeeeeeeeeeeeeeeee413d31b23ceeeeee2feeeeee1aeeeeee403a2cb039eeeeee2aeeeeee15eeeeee3f3727ac36eeeeee25eeeeee0eeeeeee3e3422a733eeeeee20eeeeee07eeeeeeeeeeeeeeeeeeeeee2feeeeeeeeeeeeeeeeeeeeeeeeeeeeee72eeeeeeeeeeeeee3f3727ac6deeeeee69eeeeee0eeeeeeeeeeeeeeeeeeeeeee20eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee1aeeeeeeeeeeeeeeeeeeeeeeeeeeeeee5beeeeeeeeeeeeeeeeeeeeeeeeeeeeee0eeeeeee3e3422a74aeeeeee20eeeeee5aeeeeeeee99eeeeeeeeeeeeeeeeeeeeeeeeeeeeee91eeeeeeeeeeeeeeeeeeeeeeeeeeeeee37eeeeeeeeeeeeeeeeeeeeeeeeeeeeee34eeeeeeeeeeeeeeeeeeeeeeeeeeee9aeeeeee3ceeeeee2feeeeee1aeeeeee92eeeeeeeeeeeeeeeeeeeeeeeeeeeeee6eeeeeeeeeeeeeeeeeeeeeeeeeeeeeee4beeeeeeeeeeeeeeeeeeeeeeeeeeeeee9a9c98b43c3b30b12f7973a21a6518aa929b90b3eeeeeeeeeeeeeeeeeeeeeeee6e7727aceeeeeeeeeeeeeeeeeeeeeeee4b5f22a7eeeeeeeeeeeeeeeeeeeeeeeeee3deeeeeeeeeeeeeeeeeeeeeeeeeeeeee3aeeeeeeeeeeeeeeeeeeeeeeeeeeeeee37eeeeeeeeeeeeeeeeeeeeeeeeeeeeee34eeeeeeeeeeeeeeeeeeeeeeeeeeee87eeeeee3ceeeeee2feeeeee1aeeeeee85eeeeee39eeeeee2aeeeeee15eeeeee6eeeeeee36eeeeee25eeeeee0eeeeeee4beeeeee33eeeeee20eeeeee07eeeeee878e31b23c3b30b12f7973a21a6518aa858d2cb039382baf2a8c83a4158b13ae6e7727ac363526ab258a7ea30e610ca84b5f22a7333221a6205e469f078905adeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee37eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee2feeeeeeeeeeeeeeeeeeeeeeeeeeeeee72eeeeeeeeeeeeee6eeeeeee36eeeeee69eeeeee0eeeeeeeeeeeeeeeeeeeeeee20eeeeeeeeeeeeeeeeeeeeeeeeeeeeee2f7973a2eeeeeeeeeeeeeeeeeeeeeeee727870a1eeeeeeee6e7727ac363526ab697667a00e610ca8eeeeeeeeeeeeeeee205e469feeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee34eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee1aeeeeeeeeeeeeeeeeeeeeeeeeeeeeee5beeeeeeeeeeeeeeeeeeeeeeeeeeeeee0eeeeeee4beeeeee33eeeeee20eeeeee5aeeeeeeeeeeeeeeeeeeeeeeeeeeeeee1a6518aaeeeeeeeeeeeeeeeeeeeeeeee5b6357a9eeeeeeeeeeeeeeeeeeeeeeee0e610ca84b5f22a7333221a6205e469f5a5d56a5eeee98eeeeeeeeeeeeeeeeeeeeeeeeeeeeee90eeeeeeeeeeeeeeeeeeeeeeeeeeeeee27eeeeeeeeeeeeeeeeeeeeeeeeeeeeee22eeeeeeeeeeeeeeeeeeeeeeeeeeeeee98eeeeee30eeeeee73eeeeee18eeeeee90eeeeeeeeeeeeeeeeeeeeeeeeeeeeee27eeeeeeeeeeeeeeeeeeeeeeeeeeeeee22eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee2feeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee98eeeeee94ee2f2e2da2eeee18eeeeee90eeeeeeeeeeeeeeeeeeeeeeeeeeeeee27eeeeeeeeeeeeeeeeeeeeeeeeeeeeee22eeeeeeeeeeeeeeeeeeeeeeeeeeeeee31eeeeeeeeeeeeeeeeeeeeeeeeeeeeee2ceeeeeeeeeeeeeeeeeeeeeeeeeeeeee27eeeeeeeeeeeeeeeeeeeeeeeeeeeeee22eeeeeeeeeeeeeeeeeeeeeeeeeeeeee31eeeeee30eeeeee73eeeeee18eeeeee2ceeeeee2beeeeee83eeeeee13eeeeee27eeeeee26eeeeee7eeeeeee0ceeeeee22eeeeee21eeeeee46eeeeee05eeeeeeeeeeeeeeeeee2feeeeeeeeeeeeeeeeeeeeeeeeeeeeee2aeeeeeeeeeeeeeeeeeeeeeeeeeeeeee25eeeeeeeeeeeeeeeeeeeeeeeeeeeeee20eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeee29eeeeeeeeeeeeeeeeeeeeeeeeeeeeee24eeeeeeeeeeeeeeeeeeeeeeeeeeeeee1feeeeeeeeeeeeeeee31eeeeee30ee2f2e2da2eeee18eeeeee2ceeeeee2bee2a2928a4eeee13eeeeee27eeeeee26ee252423a3eeee0ceeeeee22eeeeee21ee201f1e9feeee05eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee27eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee73eeeeeeeeeeeeeeeeeeeeeeeeeeeeee70eeeeeeeeeeeeee27eeeeee26eeeeee67eeeeee0ceeeeeeeeeeeeeeeeeeeeee46eeeeeeeeeeeeeeeeeeeeeeeeee2feeeeeeeeeeeeeeeeeeeeeeeeeeeeee72eeeeeeeeeeeeeeeeeeeeeeeeeeeeee69eeeeeeeeeeeeeeeeeeeeeeeeeeeeee20eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee2eeeeeeeeeeeeeeeeeeeeeeeeeeeeeee71eeeeeeeeeeeeeeeeeeeeeeeeeeeeee68eeeeeeeeeeeeeeeeeeeeeeeeeeeeee1feeeeeeeeeeeeeeeeeeeeeeeeeeee2f2e2da2eeeeeeeeeeeeeeeeeeeeeeee727175a1eeeeeeeeeeee27eeeeee6bee696874a0eeee0ceeeeeeeeeeeeeeeeee201f1e9feeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee22eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee18eeeeeeeeeeeeeeeeeeeeeeeeeeeeee57eeeeeeeeeeeeeeeeeeeeeeeeeeeeee0ceeeeee22eeeeee21eeeeee46eeeeee56eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee20eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee1feeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee18eeeeeeeeeeeeeeeeeeeeeeeeeeeeee57eeeeeeeeeeeeeeeeeeeeeeeeeeeeee0ceeeeee22eeeeee48ee201f1e9feeee56ee9e99989796eeeeee2feeeeee1aeeeeee9d91908feeeeeeeeeeeeeeeeeeeeeeee3f372711eeeeeeeeeeeeeeeeeeeeeeee3e34220aeeeeeeeeeeeeeeeeeeeeeeee9a9c98973c3b301c2f79731b1a651864929b908feeeeeeeeeeeeeeeeeeeeeeee6e772711eeeeeeeeeeeeeeeeeeeeeeee4b5f220aeeeeeeeeeeeeeeeeeeeeeeeeeeee98eeeeee94ee2f2e2d1beeee18eeeeee90eeeeeeeeeeeeeeeeeeeeeeeeeeeeee27eeeeeeeeeeeeeeeeeeeeeeeeeeeeee22eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee1aeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee19eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee18eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee9a999897969594932f2e731b555453179291908feeeeeeeeeeeeeeeeeeeeeeee6e372711eeeeeeeeeeeeeeeeeeeeeeee4b34220aeeeeeeeeeeeeeeeeeeeeeeee878e311d3c3b301c2f79731b1a651864858d2c0339382b162a8c8301158b13006e77271136352610258a7e0f0e610c604b5f220a33322109205e460807890588eeeeeeeeeeeeeeeeeeeeeeee1aeeeeeeeeeeeeeeeeeeeeeeeeeeeeee15eeeeeeeeeeeeeeeeeeeeeeeeeeeeee0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeee07eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee19eeeeeeeeeeeeeeeeeeeeeeeeeeeeee14eeeeeeeeeeeeeeeeeeeeeeeeeeeeee0deeeeeeeeeeeeeeeeeeeeeeeeeeeeee06eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee18eeeeeeeeeeeeeeeeeeeeeeeeeeeeee13eeeeeeeeeeeeeeeeeeeeeeeeeeeeee0ceeeeeeeeeeeeeeeeeeeeeeeeeeeeee05ee873d311d3c86301c2f2e731b55545317853a2c0339842b162a298301828180126e372711367f261025247e0f4e4d4c0b4b34220a337d2109201f46087c7b7a04eeeeeeeeeeeeeeee2feeeeeeeeeeeeeeeeeeeeeeeeeeeeee72eeeeeeeeeeeeee3f3727116deeeeee69eeeeee0eeeeeeeeeeeeeeeeeeeeeee20eeeeeeeeeeeeeeeeeeeeeeeeeeeeee2f79731beeeeeeeeeeeeeeeeeeeeeeee7278706feeeeeeee6e77271136352610697667660e610c60eeeeeeeeeeeeeeee205e4608eeeeeeeeeeeeeeeeeeeeeeee2f2e2d1beeeeeeeeeeeeeeeeeeeeeeee7271756feeeeeeeeeeee27eeeeee6bee69687466eeee0ceeeeeeeeeeeeeeeeee201f1e08eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee0deeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee0ceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee2f2e731beeeeeeeeeeeeeeeeeeeeeeee7271706feeeeeeee6e3727116d6c6b6a696867664e4d4c0beeeeeeeeeeeeeeee201f4608eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee1aeeeeeeeeeeeeeeeeeeeeeeeeeeeeee5beeeeeeeeeeeeeeeeeeeeeeeeeeeeee0eeeeeee3e34220a4aeeeeee20eeeeee5aeeeeeeeeeeeeeeeeeeeeeeeeeeeeee1a651864eeeeeeeeeeeeeeeeeeeeeeee5b635762eeeeeeeeeeeeeeeeeeeeeeee0e610c604b5f220a33322109205e46085a5d565ceeeeeeeeeeeeeeeeeeeeeeeeeeee18eeeeeeeeeeeeeeeeeeeeeeeeeeeeee57eeeeeeeeeeeeeeeeeeeeeeeeeeeeee0ceeeeee22eeeeee48ee201f1e08eeee56eeeeeeeeeeeeeeeeeeeeeeeeee1aeeeeeeeeeeeeeeeeeeeeeeeeeeeeee5beeeeeeeeeeeeeeeeeeeeeeeeeeeeee0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeee5aeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee19eeeeeeeeeeeeeeeeeeeeeeeeeeeeee59eeeeeeeeeeeeeeeeeeeeeeeeeeeeee0deeeeeeeeeeeeeeeeeeeeeeeeeeeeee58eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee18eeeeeeeeeeeeeeeeeeeeeeeeeeeeee57eeeeeeeeeeeeeeeeeeeeeeeeeeeeee0ceeeeeeeeeeeeeeeeeeeeeeeeeeeeee56eeeeeeeeeeeeeeeeeeeeeeeeee55545317eeeeeeeeeeeeeeeeeeeeeeee5251504feeeeeeeeeeeeeeeeeeeeeeee4e4d4c0b4b34220a4a494847201f460845444342413d311d3ceeeeee2feeeeee1aeeeeee403a2c0339eeeeee2aeeeeee15eeeeee3f37271136eeeeee25eeeeee0eeeeeee3e34220a33eeeeee20eeeeee07eeeeeeee3deeee3c3b301cee2eeeeeee19eeeeee3aeeee39382b16ee29eeeeee14eeeeee37eeee36352610ee24eeeeee0deeeeee34eeee33322109ee1feeeeee06eeeeeeee31eeeeee30ee2f2e2d1beeee18eeeeee2ceeeeee2bee2a292801eeee13eeeeee27eeeeee26ee2524230feeee0ceeeeee22eeeeee21ee201f1e08eeee05eeeeeeee1deeeeee1ceeeeee1b1a191817eeeeee03eeeeee16eeeeee0115141312eeeeee11eeeeee10eeeeee0f0e0d0c0beeeeee0aeeeeee09eeeeee0807060504
def Levels : ℕ := 0x238a4000000fb920000006d810000002eb1000000136200000007c400000002f7000000010f00000000580000000019000000000600000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044070000001ed62000000dd5500000062090000002abe0000001244000000079b000000030f000000012c000000006b00000000220000000009000000000200000000000000041c24000001db22000000d4200000005d5e000000285c000000110a00000006f800000002ba000000010000000000550000000018000000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fff00000017ff0000000bff00000005ff00000002ff000000017f00000000bf000000005f000000002f0000000017000000000b00000000050000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bc1c0000013d1a0000008e180000003ed60000001b540000000ba200000004d000000001ea00000000b8000000003f0000000012000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bff00000005ff00000002ff000000017f00000000bf000000005f000000002f0000000017000000000b000000000500000000020000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022ca5000000f5930000006a820000002d3200000012a3000000076500000002c800000000f8000000004d00000000140000000004000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bff00000005ff00000002ff000000017f00000000bf000000005f000000002f0000000017000000000b00000000050000000002000000000100000000000000000000000005b4bf00000280c3000001142600000074660000002fb100000012d50000000714000000027c00000000ca0000000037000000000c0000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044070000001ed62000000dd5500000062090000002abe0000001244000000079b000000030f000000012c000000006b0000000022000000000900000000020000000000000009247c0000041cda000001d40f000000cd19000000584600000025240000000f2d00000005f7000000023900000000c4000000003b000000000e00000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005fef0000002ff000000017f10000000bf200000005f300000002f4000000017500000000b6000000005700000000280000000011000000000600000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044086000001ed76000000dd6700000062190000002acc000000125000000007a500000003170000000132000000006f00000000240000000009000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047ef00000023f000000011f100000008f20000000473000000023400000001150000000086000000003f000000001c000000000b0000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000000c0000000006000000000300000000018000000000c0000000006000000000300000000018000000000c00000000060000000003000000000100000000010000044086000001ed76000000dd6700000062190000002acc000000125000000007a500000003170000000132000000006f000000002400000000090000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022966000000fb58000000710b000000323f0000001604000000097a00000003fd00000001a100000000a3000000003b0000000012000000000300000000010000000000000005b4bf00000280c3000001142600000074660000002fb100000012d50000000714000000027c00000000ca0000000037000000000c000000000300000000000000000000000009247c0000041cda000001d40f000000cd19000000584600000025240000000f2d00000005f7000000023900000000c4000000003b000000000e00000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017f3d000000af330000004f6a00000023a20000000fcb00000006e500000002f4000000013c00000000800000000032000000001300000000060000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011d88a000007cf690000035b9a000001696d00000093b60000003a2d00000015ce00000007a1000000026a00000000a700000000220000000003000000000000000000000000002ff000000017f10000000bf200000005f300000002f4000000017500000000b600000000570000000028000000001100000000060000000001000000000000000000000000041c24000001db22000000d4200000005d5e000000285c000000110a00000006f800000002ba0000000100000000005500000000180000000005000000000000000000000000022ca5000000f5930000006a820000002d3200000012a3000000076500000002c800000000f8000000004d0000000014000000000400000000010000000000000000000000001a38b100000b8412000004f8f90000021a32000000dd8d000000581e000000217d0000000bf600000003e9000000011e00000000410000000009000000000000000000000000044070000001ed62000000dd5500000062090000002abe0000001244000000079b000000030f000000012c000000006b0000000022000000000900000000020000000000000004d7d00000021a7c000000e4ed0000005ea300000025ae0000000e3e00000004ff0000000191000000006900000000140000000002000000000000000000000000000000000019899a00000aed4c000004921b000001dbb5000000ba7800000045ae000000186900000007cf000000022e000000007c0000000011000000000000000000000000000000000009f0dc000004799c000001fda1000000df6b000000602a000000286e000000107b0000000671000000025f00000000cc000000003b000000000e00000000020000000000000002bc1c0000013d1a0000008e180000003ed60000001b540000000ba200000004d000000001ea00000000b8000000003f000000001200000000030000000000000000000000000023f400000011f500000008f6000000047700000002380000000119000000008a00000000430000000020000000000f00000000070000000003000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000113220000007920000000345e000000161c000000090a0000000388000000014a000000006c000000001d0000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002291a000000fb1800000070d6000000321400000015e2000000096000000003ea0000000194000000009b000000003700000000110000000003000000000100000000000000002fff00000017ff0000000bff00000005ff00000002ff000000017f00000000bf000000005f000000002f0000000017000000000b0000000005000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c856000001434a000000913f00000040750000001c2c0000000c14000000050d000000020b00000000ca00000000490000000018000000000700000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ff300000017f40000000bf500000005f600000002f7000000017800000000b9000000005a000000002b0000000014000000000900000000040000000001000000000000000018000000000c0000000006000000000300000000018000000000c0000000006000000000300000000018000000000c000000000600000000030000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ff300000017f40000000bf500000005f600000002f7000000017800000000b9000000005a000000002b00000000140000000009000000000400000000010000000000000002c856000001434a000000913f00000040750000001c2c0000000c14000000050d000000020b00000000ca00000000490000000018000000000700000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041c24000001db22000000d4200000005d5e000000285c000000110a00000006f800000002ba000000010000000000550000000018000000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bc1c0000013d1a0000008e180000003ed60000001b540000000ba200000004d000000001ea00000000b8000000003f000000001200000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a38b100000b8412000004f8f90000021a32000000dd8d000000581e000000217d0000000bf600000003e9000000011e0000000041000000000900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000477e000000238e000000119d00000008ab0000000438000000020400000000ef0000000069000000002a000000000e0000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fff00000017ff0000000bff00000005ff00000002ff000000017f00000000bf000000005f000000002f0000000017000000000b00000000050000000002000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047ad00000023b900000011c400000008ce0000000457000000021f0000000106000000007c00000000390000000019000000000a00000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000220a6000000ef9400000067830000002bb300000011e40000000706000000029900000000e10000000042000000000f0000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044070000001ed62000000dd5500000062090000002abe0000001244000000079b000000030f000000012c000000006b000000002200000000090000000001000000000000002099c700000e61080000063dd1000002a7ee0000011a2f00000071680000002bb10000000fe60000000557000000019800000000650000000012000000000100000000000000003bf00000001df10000000ef2000000077300000003b400000001d500000000e6000000006f00000000340000000017000000000900000000020000000001000000000000000238a4000000fb920000006d810000002eb1000000136200000007c400000002f7000000010f000000005800000000190000000006000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000477e000000238e000000119d00000008ab0000000438000000020400000000ef0000000069000000002a000000000e000000000300000000000000000000000000000000000493a100000216af000000f1bc0000006c080000002f93000000148d00000008a600000003820000000159000000007a0000000026000000000a000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000220a6000000ef9400000067830000002bb300000011e40000000706000000029900000000e10000000042000000000f000000000200000000000000000000000000000000002099c700000e61080000063dd1000002a7ee0000011a2f00000071680000002bb10000000fe6000000055700000001980000000065000000001200000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303c900000160d30000009fdc00000047a40000001fab0000000dc100000005d6000000026600000000f10000000058000000001c0000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000006000000000300000000018000000000c0000000006000000000300000000018000000000c000000000600000000030000000001000000000100000000000000002fff00000017ff0000000bff00000005ff00000002ff000000017f00000000bf000000005f000000002f0000000017000000000b000000000500000000020000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000000c0000000006000000000300000000018000000000c0000000006000000000300000000018000000000c00000000060000000003000000000200000000010000000bff00000005ff00000002ff000000017f00000000bf000000005f000000002f0000000017000000000b000000000500000000020000000001000000000000000000000000044070000001ed62000000dd5500000062090000002abe0000001244000000079b000000030f000000012c000000006b000000002200000000090000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044070000001ed62000000dd5500000062090000002abe0000001244000000079b000000030f000000012c000000006b00000000220000000009000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047ad00000023b900000011c400000008ce0000000457000000021f0000000106000000007c00000000390000000019000000000a000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023f400000011f500000008f6000000047700000002380000000119000000008a00000000430000000020000000000f000000000700000000030000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022966000000fb58000000710b000000323f0000001604000000097a00000003fd00000001a100000000a3000000003b000000001200000000030000000001000000000000000f5219000006dde100000309ac000001527a000000904b0000003bdf00000017f60000000920000000033d00000001090000000048000000000f000000000200000000000000002fff00000017ff0000000bff00000005ff00000002ff000000017f00000000bf000000005f000000002f0000000017000000000b00000000050000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000493a100000216af000000f1bc0000006c080000002f93000000148d00000008a600000003820000000159000000007a0000000026000000000a0000000002000000000000014f08460000856f08000033dd8600001393dc000007213e0000027bc0000000d13e0000003ff400000011ae000000043c00000000d0000000001b0000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016a15a7000090d8a10000388dc9000015707b000007d643000002bc7d000000e685000000461f0000001323000000047700000000d2000000001c000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a316d00000495410000020918000000e3f200000061cf00000028ef00000010920000000668000000025100000000c100000000340000000009000000000000000000000000017f3d000000af330000004f6a00000023a20000000fcb00000006e500000002f4000000013c00000000800000000032000000001300000000060000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303c900000160d30000009fdc00000047a40000001fab0000000dc100000005d6000000026600000000f10000000058000000001c00000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019899a00000aed4c000004921b000001dbb5000000ba7800000045ae000000186900000007cf000000022e000000007c00000000110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001514c600000943a100000400ce000001b19d000000b2a200000047150000001b0200000009a1000000032200000000e30000000033000000000600000000010000000000000005b4bf00000280c3000001142600000074660000002fb100000012d50000000714000000027c00000000ca0000000037000000000c0000000003000000000000000000000000b0e43c000046c60600001ba6cb00000a7f6d000003d8de0000015944000000724d000000230b00000009a400000002400000000066000000000900000000010000000000000009247c0000041cda000001d40f000000cd19000000584600000025240000000f2d00000005f7000000023900000000c4000000003b000000000e00000000020000000000000141c36100007f573d000031192000001256b800000695f30000024023000000b8a2000000364e0000000e2d000000031b0000000084000000000e00000000000000000000

def cell (width : ℕ) (bits i : ℕ) := (bits >>> (width*i)) % (2^width)
def col (s : ℕ) := cell 6 C s
def mid (s : ℕ) := cell 4 M s
def dst (s c : ℕ) := cell 8 Next (64*s+c)
def seam (c d : ℕ) := cell 5 Seams (64*c+d)
def row (s : ℕ) := cell 560 Levels s
def md (k p : ℕ) := cell 8 Moves (32*k+p)
def num (k : ℕ) := cell 8 Masks k
end SlantedFast

namespace SlantedGrid
open SlantedMonitor

abbrev Ix := Fin 238

def colId (s : Ix) : Fin 64 := ⟨SlantedFast.col s.val % 64,by omega⟩
def maskId (s : Ix) : Fin 14 := ⟨SlantedFast.mid s.val % 14,by omega⟩
def seamId (c d : Fin 64) : Fin 32 := ⟨SlantedFast.seam c.val d.val % 32,by omega⟩
def nextRaw (s : Ix) (c : Fin 64) := SlantedFast.dst s.val c.val
def nextIx (s : Ix) (c : Fin 64) : Ix := ⟨nextRaw s c % 238,by omega⟩
def kills (s : Ix) (c : Fin 64) : Bool := decide (nextRaw s c = 238)
def st (s : Ix) : State := (colorcol (colId s),maskAt (maskId s))

def push (v : Ix → ℕ) (s : Ix) : ℕ :=
  ∑ c : Fin 64, if kills s c then 0 else v (nextIx s c)

instance (s : State) : Decidable (accept s) := by unfold accept lastOK safe; infer_instance

def level (n : ℕ) (s : Ix) := (SlantedFast.row s.val >>> (40*n)) % 1099511627776


def edgeCheck (s : Ix) (c : Fin 64) : Prop :=
  let raw := moved (maskId s) (seamId (colId s) c)
  if kills s c then raw.testBit 0 = true else
    colId (nextIx s c) = c ∧ masks[(maskId (nextIx s c)).val]! = raw

instance (s : Ix) (c : Fin 64) : Decidable (edgeCheck s c) := by
  unfold edgeCheck; infer_instance

def page (k : Fin 30) (j : Fin 8) : Ix := ⟨(8*k.val+j.val)%238,by omega⟩

theorem pages_cover {P : Ix → Prop} (h : ∀ i j, P (page i j)) (s : Ix) : P s := by
  let i : Fin 30 := ⟨s.val/8,by omega⟩
  let j : Fin 8 := ⟨s.val%8,by omega⟩
  have e : page i j = s := Fin.ext (by change (8*(s.val/8)+s.val%8)%238 = s.val; omega)
  exact e ▸ h i j

end SlantedGrid

namespace SlantedGrid

def seamCheck (c d : Fin 64) : Prop := patCode (pattern (colorcol c) (colorcol d)) = seamId c d

instance (c d : Fin 64) : Decidable (seamCheck c d) := by unfold seamCheck; infer_instance

private theorem seam_0 : ∀ j : Fin 64, seamCheck 0 j := by decide +kernel
private theorem seam_1 : ∀ j : Fin 64, seamCheck 1 j := by decide +kernel
private theorem seam_2 : ∀ j : Fin 64, seamCheck 2 j := by decide +kernel
private theorem seam_3 : ∀ j : Fin 64, seamCheck 3 j := by decide +kernel
private theorem seam_4 : ∀ j : Fin 64, seamCheck 4 j := by decide +kernel
private theorem seam_5 : ∀ j : Fin 64, seamCheck 5 j := by decide +kernel
private theorem seam_6 : ∀ j : Fin 64, seamCheck 6 j := by decide +kernel
private theorem seam_7 : ∀ j : Fin 64, seamCheck 7 j := by decide +kernel
private theorem seam_8 : ∀ j : Fin 64, seamCheck 8 j := by decide +kernel
private theorem seam_9 : ∀ j : Fin 64, seamCheck 9 j := by decide +kernel
private theorem seam_10 : ∀ j : Fin 64, seamCheck 10 j := by decide +kernel
private theorem seam_11 : ∀ j : Fin 64, seamCheck 11 j := by decide +kernel
private theorem seam_12 : ∀ j : Fin 64, seamCheck 12 j := by decide +kernel
private theorem seam_13 : ∀ j : Fin 64, seamCheck 13 j := by decide +kernel
private theorem seam_14 : ∀ j : Fin 64, seamCheck 14 j := by decide +kernel
private theorem seam_15 : ∀ j : Fin 64, seamCheck 15 j := by decide +kernel
private theorem seam_16 : ∀ j : Fin 64, seamCheck 16 j := by decide +kernel
private theorem seam_17 : ∀ j : Fin 64, seamCheck 17 j := by decide +kernel
private theorem seam_18 : ∀ j : Fin 64, seamCheck 18 j := by decide +kernel
private theorem seam_19 : ∀ j : Fin 64, seamCheck 19 j := by decide +kernel
private theorem seam_20 : ∀ j : Fin 64, seamCheck 20 j := by decide +kernel
private theorem seam_21 : ∀ j : Fin 64, seamCheck 21 j := by decide +kernel
private theorem seam_22 : ∀ j : Fin 64, seamCheck 22 j := by decide +kernel
private theorem seam_23 : ∀ j : Fin 64, seamCheck 23 j := by decide +kernel
private theorem seam_24 : ∀ j : Fin 64, seamCheck 24 j := by decide +kernel
private theorem seam_25 : ∀ j : Fin 64, seamCheck 25 j := by decide +kernel
private theorem seam_26 : ∀ j : Fin 64, seamCheck 26 j := by decide +kernel
private theorem seam_27 : ∀ j : Fin 64, seamCheck 27 j := by decide +kernel
private theorem seam_28 : ∀ j : Fin 64, seamCheck 28 j := by decide +kernel
private theorem seam_29 : ∀ j : Fin 64, seamCheck 29 j := by decide +kernel
private theorem seam_30 : ∀ j : Fin 64, seamCheck 30 j := by decide +kernel
private theorem seam_31 : ∀ j : Fin 64, seamCheck 31 j := by decide +kernel
private theorem seam_32 : ∀ j : Fin 64, seamCheck 32 j := by decide +kernel
private theorem seam_33 : ∀ j : Fin 64, seamCheck 33 j := by decide +kernel
private theorem seam_34 : ∀ j : Fin 64, seamCheck 34 j := by decide +kernel
private theorem seam_35 : ∀ j : Fin 64, seamCheck 35 j := by decide +kernel
private theorem seam_36 : ∀ j : Fin 64, seamCheck 36 j := by decide +kernel
private theorem seam_37 : ∀ j : Fin 64, seamCheck 37 j := by decide +kernel
private theorem seam_38 : ∀ j : Fin 64, seamCheck 38 j := by decide +kernel
private theorem seam_39 : ∀ j : Fin 64, seamCheck 39 j := by decide +kernel
private theorem seam_40 : ∀ j : Fin 64, seamCheck 40 j := by decide +kernel
private theorem seam_41 : ∀ j : Fin 64, seamCheck 41 j := by decide +kernel
private theorem seam_42 : ∀ j : Fin 64, seamCheck 42 j := by decide +kernel
private theorem seam_43 : ∀ j : Fin 64, seamCheck 43 j := by decide +kernel
private theorem seam_44 : ∀ j : Fin 64, seamCheck 44 j := by decide +kernel
private theorem seam_45 : ∀ j : Fin 64, seamCheck 45 j := by decide +kernel
private theorem seam_46 : ∀ j : Fin 64, seamCheck 46 j := by decide +kernel
private theorem seam_47 : ∀ j : Fin 64, seamCheck 47 j := by decide +kernel
private theorem seam_48 : ∀ j : Fin 64, seamCheck 48 j := by decide +kernel
private theorem seam_49 : ∀ j : Fin 64, seamCheck 49 j := by decide +kernel
private theorem seam_50 : ∀ j : Fin 64, seamCheck 50 j := by decide +kernel
private theorem seam_51 : ∀ j : Fin 64, seamCheck 51 j := by decide +kernel
private theorem seam_52 : ∀ j : Fin 64, seamCheck 52 j := by decide +kernel
private theorem seam_53 : ∀ j : Fin 64, seamCheck 53 j := by decide +kernel
private theorem seam_54 : ∀ j : Fin 64, seamCheck 54 j := by decide +kernel
private theorem seam_55 : ∀ j : Fin 64, seamCheck 55 j := by decide +kernel
private theorem seam_56 : ∀ j : Fin 64, seamCheck 56 j := by decide +kernel
private theorem seam_57 : ∀ j : Fin 64, seamCheck 57 j := by decide +kernel
private theorem seam_58 : ∀ j : Fin 64, seamCheck 58 j := by decide +kernel
private theorem seam_59 : ∀ j : Fin 64, seamCheck 59 j := by decide +kernel
private theorem seam_60 : ∀ j : Fin 64, seamCheck 60 j := by decide +kernel
private theorem seam_61 : ∀ j : Fin 64, seamCheck 61 j := by decide +kernel
private theorem seam_62 : ∀ j : Fin 64, seamCheck 62 j := by decide +kernel
private theorem seam_63 : ∀ j : Fin 64, seamCheck 63 j := by decide +kernel

theorem seams_ok (c d : Fin 64) : patCode (pattern (colorcol c) (colorcol d)) = seamId c d := by
  fin_cases c
  · exact seam_0 d
  · exact seam_1 d
  · exact seam_2 d
  · exact seam_3 d
  · exact seam_4 d
  · exact seam_5 d
  · exact seam_6 d
  · exact seam_7 d
  · exact seam_8 d
  · exact seam_9 d
  · exact seam_10 d
  · exact seam_11 d
  · exact seam_12 d
  · exact seam_13 d
  · exact seam_14 d
  · exact seam_15 d
  · exact seam_16 d
  · exact seam_17 d
  · exact seam_18 d
  · exact seam_19 d
  · exact seam_20 d
  · exact seam_21 d
  · exact seam_22 d
  · exact seam_23 d
  · exact seam_24 d
  · exact seam_25 d
  · exact seam_26 d
  · exact seam_27 d
  · exact seam_28 d
  · exact seam_29 d
  · exact seam_30 d
  · exact seam_31 d
  · exact seam_32 d
  · exact seam_33 d
  · exact seam_34 d
  · exact seam_35 d
  · exact seam_36 d
  · exact seam_37 d
  · exact seam_38 d
  · exact seam_39 d
  · exact seam_40 d
  · exact seam_41 d
  · exact seam_42 d
  · exact seam_43 d
  · exact seam_44 d
  · exact seam_45 d
  · exact seam_46 d
  · exact seam_47 d
  · exact seam_48 d
  · exact seam_49 d
  · exact seam_50 d
  · exact seam_51 d
  · exact seam_52 d
  · exact seam_53 d
  · exact seam_54 d
  · exact seam_55 d
  · exact seam_56 d
  · exact seam_57 d
  · exact seam_58 d
  · exact seam_59 d
  · exact seam_60 d
  · exact seam_61 d
  · exact seam_62 d
  · exact seam_63 d

end SlantedGrid

namespace SlantedGrid

def edgeArithmetic (s : Ix) (c : Fin 64) : Prop :=
  let m := SlantedFast.md (maskId s).val (seamId (colId s) c).val
  if kills s c then m.testBit 0 = true else
    colId (nextIx s c) = c ∧ SlantedFast.num (maskId (nextIx s c)).val = m

instance (s : Ix) (c : Fin 64) : Decidable (edgeArithmetic s c) := by
  unfold edgeArithmetic
  infer_instance

private theorem mask_agree : ∀ i : Fin 14, masks[i.val]! = SlantedFast.num i.val := by decide +kernel
private theorem move_agree : ∀ (i : Fin 14) (p : Fin 32), moved i p = SlantedFast.md i.val p.val :=
  by decide +kernel

private theorem agree (s : Ix) (c : Fin 64) : edgeArithmetic s c ↔ edgeCheck s c := by
  simp only [edgeArithmetic,edgeCheck,move_agree,mask_agree]

set_option maxHeartbeats 3000000 in
private theorem edge_0 : ∀ (j : Fin 8) (c : Fin 64), edgeArithmetic (page 0 j) c := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem edge_1 : ∀ (j : Fin 8) (c : Fin 64), edgeArithmetic (page 1 j) c := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem edge_2 : ∀ (j : Fin 8) (c : Fin 64), edgeArithmetic (page 2 j) c := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem edge_3 : ∀ (j : Fin 8) (c : Fin 64), edgeArithmetic (page 3 j) c := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem edge_4 : ∀ (j : Fin 8) (c : Fin 64), edgeArithmetic (page 4 j) c := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem edge_5 : ∀ (j : Fin 8) (c : Fin 64), edgeArithmetic (page 5 j) c := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem edge_6 : ∀ (j : Fin 8) (c : Fin 64), edgeArithmetic (page 6 j) c := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem edge_7 : ∀ (j : Fin 8) (c : Fin 64), edgeArithmetic (page 7 j) c := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem edge_8 : ∀ (j : Fin 8) (c : Fin 64), edgeArithmetic (page 8 j) c := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem edge_9 : ∀ (j : Fin 8) (c : Fin 64), edgeArithmetic (page 9 j) c := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem edge_10 : ∀ (j : Fin 8) (c : Fin 64), edgeArithmetic (page 10 j) c := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem edge_11 : ∀ (j : Fin 8) (c : Fin 64), edgeArithmetic (page 11 j) c := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem edge_12 : ∀ (j : Fin 8) (c : Fin 64), edgeArithmetic (page 12 j) c := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem edge_13 : ∀ (j : Fin 8) (c : Fin 64), edgeArithmetic (page 13 j) c := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem edge_14 : ∀ (j : Fin 8) (c : Fin 64), edgeArithmetic (page 14 j) c := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem edge_15 : ∀ (j : Fin 8) (c : Fin 64), edgeArithmetic (page 15 j) c := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem edge_16 : ∀ (j : Fin 8) (c : Fin 64), edgeArithmetic (page 16 j) c := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem edge_17 : ∀ (j : Fin 8) (c : Fin 64), edgeArithmetic (page 17 j) c := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem edge_18 : ∀ (j : Fin 8) (c : Fin 64), edgeArithmetic (page 18 j) c := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem edge_19 : ∀ (j : Fin 8) (c : Fin 64), edgeArithmetic (page 19 j) c := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem edge_20 : ∀ (j : Fin 8) (c : Fin 64), edgeArithmetic (page 20 j) c := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem edge_21 : ∀ (j : Fin 8) (c : Fin 64), edgeArithmetic (page 21 j) c := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem edge_22 : ∀ (j : Fin 8) (c : Fin 64), edgeArithmetic (page 22 j) c := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem edge_23 : ∀ (j : Fin 8) (c : Fin 64), edgeArithmetic (page 23 j) c := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem edge_24 : ∀ (j : Fin 8) (c : Fin 64), edgeArithmetic (page 24 j) c := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem edge_25 : ∀ (j : Fin 8) (c : Fin 64), edgeArithmetic (page 25 j) c := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem edge_26 : ∀ (j : Fin 8) (c : Fin 64), edgeArithmetic (page 26 j) c := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem edge_27 : ∀ (j : Fin 8) (c : Fin 64), edgeArithmetic (page 27 j) c := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem edge_28 : ∀ (j : Fin 8) (c : Fin 64), edgeArithmetic (page 28 j) c := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem edge_29 : ∀ (j : Fin 8) (c : Fin 64), edgeArithmetic (page 29 j) c := by decide +kernel

theorem indices_ok (s : Ix) (c : Fin 64) : edgeCheck s c := by
  rw [← agree]
  apply pages_cover (s := s)
  intro i j
  fin_cases i
  · exact edge_0 j c
  · exact edge_1 j c
  · exact edge_2 j c
  · exact edge_3 j c
  · exact edge_4 j c
  · exact edge_5 j c
  · exact edge_6 j c
  · exact edge_7 j c
  · exact edge_8 j c
  · exact edge_9 j c
  · exact edge_10 j c
  · exact edge_11 j c
  · exact edge_12 j c
  · exact edge_13 j c
  · exact edge_14 j c
  · exact edge_15 j c
  · exact edge_16 j c
  · exact edge_17 j c
  · exact edge_18 j c
  · exact edge_19 j c
  · exact edge_20 j c
  · exact edge_21 j c
  · exact edge_22 j c
  · exact edge_23 j c
  · exact edge_24 j c
  · exact edge_25 j c
  · exact edge_26 j c
  · exact edge_27 j c
  · exact edge_28 j c
  · exact edge_29 j c

end SlantedGrid

namespace SlantedGrid

abbrev radix : ℕ := 1099511627776

def lo (s : Ix) := SlantedFast.row s.val % (radix^13)
def hi (s : Ix) := SlantedFast.row s.val / radix
def ks := List.range 13

def digitsOK (s : Ix) : Prop :=
  Nat.ofDigits radix (ks.map fun k => level k s) = lo s ∧
  Nat.ofDigits radix (ks.map fun k => level (k+1) s) = hi s ∧
  ∀ k : Fin 14, level k.val s ≤ 30000000

instance (s : Ix) : Decidable (digitsOK s) := by unfold digitsOK; infer_instance

def rowOK (s : Ix) : Prop := push lo s = hi s
instance (s : Ix) : Decidable (rowOK s) := by unfold rowOK; infer_instance

private theorem extend_digits (l : List ℕ) (s : Ix) :
    Nat.ofDigits radix (l.map fun k => push (level k) s) =
      push (fun j => Nat.ofDigits radix (l.map fun k => level k j)) s := by
  induction l with
  | nil => simp [push]
  | cons k l ih =>
    simp only [List.map_cons,Nat.ofDigits_cons,ih]
    simp only [push,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    split <;> simp

theorem unpack_levels (ds : ∀ s, digitsOK s) (rs : ∀ s, rowOK s)
    (k : Fin 13) (s : Ix) : push (level k.val) s = level (k.val+1) s := by
  have digit_bound (k : ℕ) (hk : k < 14) (j : Ix) : level k j ≤ 30000000 :=
    (ds j).2.2 ⟨k,hk⟩
  have hsmall (k : ℕ) (hk : k < 13) : push (level k) s < radix := by
    calc
      push (level k) s ≤ ∑ _ : Fin 64, (30000000 : ℕ) := by
        apply Finset.sum_le_sum
        intro c _
        split
        · decide
        · exact digit_bound k (by omega) _
      _ < radix := by decide +kernel
  have e : Nat.ofDigits radix (ks.map fun k => push (level k) s) =
      Nat.ofDigits radix (ks.map fun k => level (k+1) s) := by
    rw [extend_digits,(ds s).2.1]
    exact (congrArg (fun f => push f s) (funext fun j => (ds j).1)).trans (rs s)
  have eqs := Nat.ofDigits_inj_of_len_eq (by decide : 1 < radix)
    (L1 := ks.map fun k => push (level k) s) (L2 := ks.map fun k => level (k+1) s)
    (by simp) (by
      intro d hd
      obtain ⟨i,hi,rfl⟩ := List.mem_map.1 hd
      exact hsmall i (List.mem_range.1 hi)) (by
      intro d hd
      obtain ⟨i,hi,rfl⟩ := List.mem_map.1 hd
      have h := List.mem_range.1 hi
      have := digit_bound (i+1) (by omega) s
      exact this.trans_lt (by decide : 30000000 < radix)) e
  exact List.map_inj_left.1 eqs k.val (List.mem_range.2 k.isLt)

end SlantedGrid

namespace SlantedGrid

set_option maxHeartbeats 3000000 in
private theorem digitsOK_0 : ∀ j : Fin 8, digitsOK (page 0 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem digitsOK_1 : ∀ j : Fin 8, digitsOK (page 1 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem digitsOK_2 : ∀ j : Fin 8, digitsOK (page 2 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem digitsOK_3 : ∀ j : Fin 8, digitsOK (page 3 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem digitsOK_4 : ∀ j : Fin 8, digitsOK (page 4 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem digitsOK_5 : ∀ j : Fin 8, digitsOK (page 5 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem digitsOK_6 : ∀ j : Fin 8, digitsOK (page 6 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem digitsOK_7 : ∀ j : Fin 8, digitsOK (page 7 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem digitsOK_8 : ∀ j : Fin 8, digitsOK (page 8 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem digitsOK_9 : ∀ j : Fin 8, digitsOK (page 9 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem digitsOK_10 : ∀ j : Fin 8, digitsOK (page 10 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem digitsOK_11 : ∀ j : Fin 8, digitsOK (page 11 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem digitsOK_12 : ∀ j : Fin 8, digitsOK (page 12 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem digitsOK_13 : ∀ j : Fin 8, digitsOK (page 13 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem digitsOK_14 : ∀ j : Fin 8, digitsOK (page 14 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem digitsOK_15 : ∀ j : Fin 8, digitsOK (page 15 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem digitsOK_16 : ∀ j : Fin 8, digitsOK (page 16 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem digitsOK_17 : ∀ j : Fin 8, digitsOK (page 17 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem digitsOK_18 : ∀ j : Fin 8, digitsOK (page 18 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem digitsOK_19 : ∀ j : Fin 8, digitsOK (page 19 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem digitsOK_20 : ∀ j : Fin 8, digitsOK (page 20 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem digitsOK_21 : ∀ j : Fin 8, digitsOK (page 21 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem digitsOK_22 : ∀ j : Fin 8, digitsOK (page 22 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem digitsOK_23 : ∀ j : Fin 8, digitsOK (page 23 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem digitsOK_24 : ∀ j : Fin 8, digitsOK (page 24 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem digitsOK_25 : ∀ j : Fin 8, digitsOK (page 25 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem digitsOK_26 : ∀ j : Fin 8, digitsOK (page 26 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem digitsOK_27 : ∀ j : Fin 8, digitsOK (page 27 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem digitsOK_28 : ∀ j : Fin 8, digitsOK (page 28 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem digitsOK_29 : ∀ j : Fin 8, digitsOK (page 29 j) := by decide +kernel
private theorem all_digitsOK (s : Ix) : digitsOK s := by
  apply pages_cover (s := s)
  intro p j
  fin_cases p
  · exact digitsOK_0 j
  · exact digitsOK_1 j
  · exact digitsOK_2 j
  · exact digitsOK_3 j
  · exact digitsOK_4 j
  · exact digitsOK_5 j
  · exact digitsOK_6 j
  · exact digitsOK_7 j
  · exact digitsOK_8 j
  · exact digitsOK_9 j
  · exact digitsOK_10 j
  · exact digitsOK_11 j
  · exact digitsOK_12 j
  · exact digitsOK_13 j
  · exact digitsOK_14 j
  · exact digitsOK_15 j
  · exact digitsOK_16 j
  · exact digitsOK_17 j
  · exact digitsOK_18 j
  · exact digitsOK_19 j
  · exact digitsOK_20 j
  · exact digitsOK_21 j
  · exact digitsOK_22 j
  · exact digitsOK_23 j
  · exact digitsOK_24 j
  · exact digitsOK_25 j
  · exact digitsOK_26 j
  · exact digitsOK_27 j
  · exact digitsOK_28 j
  · exact digitsOK_29 j
set_option maxHeartbeats 3000000 in
private theorem rowOK_0 : ∀ j : Fin 8, rowOK (page 0 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem rowOK_1 : ∀ j : Fin 8, rowOK (page 1 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem rowOK_2 : ∀ j : Fin 8, rowOK (page 2 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem rowOK_3 : ∀ j : Fin 8, rowOK (page 3 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem rowOK_4 : ∀ j : Fin 8, rowOK (page 4 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem rowOK_5 : ∀ j : Fin 8, rowOK (page 5 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem rowOK_6 : ∀ j : Fin 8, rowOK (page 6 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem rowOK_7 : ∀ j : Fin 8, rowOK (page 7 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem rowOK_8 : ∀ j : Fin 8, rowOK (page 8 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem rowOK_9 : ∀ j : Fin 8, rowOK (page 9 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem rowOK_10 : ∀ j : Fin 8, rowOK (page 10 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem rowOK_11 : ∀ j : Fin 8, rowOK (page 11 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem rowOK_12 : ∀ j : Fin 8, rowOK (page 12 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem rowOK_13 : ∀ j : Fin 8, rowOK (page 13 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem rowOK_14 : ∀ j : Fin 8, rowOK (page 14 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem rowOK_15 : ∀ j : Fin 8, rowOK (page 15 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem rowOK_16 : ∀ j : Fin 8, rowOK (page 16 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem rowOK_17 : ∀ j : Fin 8, rowOK (page 17 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem rowOK_18 : ∀ j : Fin 8, rowOK (page 18 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem rowOK_19 : ∀ j : Fin 8, rowOK (page 19 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem rowOK_20 : ∀ j : Fin 8, rowOK (page 20 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem rowOK_21 : ∀ j : Fin 8, rowOK (page 21 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem rowOK_22 : ∀ j : Fin 8, rowOK (page 22 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem rowOK_23 : ∀ j : Fin 8, rowOK (page 23 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem rowOK_24 : ∀ j : Fin 8, rowOK (page 24 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem rowOK_25 : ∀ j : Fin 8, rowOK (page 25 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem rowOK_26 : ∀ j : Fin 8, rowOK (page 26 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem rowOK_27 : ∀ j : Fin 8, rowOK (page 27 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem rowOK_28 : ∀ j : Fin 8, rowOK (page 28 j) := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem rowOK_29 : ∀ j : Fin 8, rowOK (page 29 j) := by decide +kernel
private theorem all_rowOK (s : Ix) : rowOK s := by
  apply pages_cover (s := s)
  intro p j
  fin_cases p
  · exact rowOK_0 j
  · exact rowOK_1 j
  · exact rowOK_2 j
  · exact rowOK_3 j
  · exact rowOK_4 j
  · exact rowOK_5 j
  · exact rowOK_6 j
  · exact rowOK_7 j
  · exact rowOK_8 j
  · exact rowOK_9 j
  · exact rowOK_10 j
  · exact rowOK_11 j
  · exact rowOK_12 j
  · exact rowOK_13 j
  · exact rowOK_14 j
  · exact rowOK_15 j
  · exact rowOK_16 j
  · exact rowOK_17 j
  · exact rowOK_18 j
  · exact rowOK_19 j
  · exact rowOK_20 j
  · exact rowOK_21 j
  · exact rowOK_22 j
  · exact rowOK_23 j
  · exact rowOK_24 j
  · exact rowOK_25 j
  · exact rowOK_26 j
  · exact rowOK_27 j
  · exact rowOK_28 j
  · exact rowOK_29 j
theorem levels_ok (k : Fin 13) (s : Ix) : push (level k.val) s = level (k.val+1) s :=
  unpack_levels all_digitsOK all_rowOK k s

end SlantedGrid

namespace SlantedGrid
open SlantedMonitor

private theorem off_mem {k : ℕ} (h : k.testBit 0 = true) : off ∈ mask k := by
  apply Finset.mem_image.2
  exact ⟨0,Finset.mem_filter.2 ⟨Finset.mem_univ _,h⟩,by decide +kernel⟩

theorem edge_value (n : ℕ) (s : Ix) (c : Fin 64) :
    ways n (advance (st s) (colorcol c)) =
      if kills s c then 0 else ways n (st (nextIx s c)) := by
  have e := indices_ok s c
  unfold edgeCheck at e
  have value : (advance (st s) (colorcol c)).2 =
      mask (moved (maskId s) (seamId (colId s) c)) := by
    change step off across (colorcol (colId s)) (colorcol c) (maskAt (maskId s)) = _
    rw [move_eq,← bitpat_code (pattern _ _),seams_ok,move_lookup]
  by_cases h : kills s c = true
  · simp only [h,if_true] at e ⊢
    apply ways_dead
    rw [value]
    exact off_mem e
  · simp only [h] at e ⊢
    apply congrArg (ways n)
    apply Prod.ext
    · exact congrArg colorcol e.1.symm
    · rw [value]
      exact congrArg mask e.2.symm

theorem local_transfer (s : Ix) (n : ℕ) :
    ways (n+1) (st s) = push (fun j => ways n (st j)) s := by
  rw [ways_succ,← colorEquiv.sum_comp]
  exact Finset.sum_congr rfl fun c _ => edge_value n s c

set_option maxHeartbeats 10000000 in
theorem zero_ok : ∀ s : Ix, (if accept (st s) then 1 else 0) = level 0 s := by decide +kernel

theorem ways_level (k : ℕ) (hk : k ≤ 13) (s : Ix) : ways k (st s) = level k s := by
  induction k generalizing s with
  | zero =>
    rw [ways_zero]
    by_cases h : accept (st s) <;> simpa [h] using zero_ok s
  | succ k ih =>
    rw [local_transfer]
    have funEq : (fun j => ways k (st j)) = level k := by
      funext j
      exact ih (by omega) j
    rw [funEq]
    exact levels_ok ⟨k,by omega⟩ s

end SlantedGrid

namespace SlantedGrid
open OMA.S_oeis_a165386

def balanced (f : ℕ → ℕ) (t : ℕ) : Prop :=
  f (t+13) + 63*f (t+11) + 363*f (t+9) + 377*f (t+7) + 60*f (t+5) =
    12*f (t+12) + 190*f (t+10) + 456*f (t+8) + 198*f (t+6) + 8*f (t+4)

instance (f : ℕ → ℕ) (t : ℕ) : Decidable (balanced f t) := by unfold balanced; infer_instance

private theorem linear_bal {ι : Type} (L : (ι → ℕ) →+ ℕ) (f : ℕ → ι → ℕ) (t : ℕ)
    (h : ∀ i, balanced (fun k => f k i) t) : balanced (fun k => L (f k)) t := by
  have e : f (t+13) + 63 • f (t+11) + 363 • f (t+9) + 377 • f (t+7) + 60 • f (t+5) =
      12 • f (t+12) + 190 • f (t+10) + 456 • f (t+8) + 198 • f (t+6) + 8 • f (t+4) := by
    funext i
    simpa only [balanced,Pi.add_apply,Pi.smul_apply,Nat.nsmul_eq_mul] using h i
  simpa only [balanced,map_add,map_nsmul,Nat.nsmul_eq_mul] using congrArg L e

private def pushHom (s : Ix) : (Ix → ℕ) →+ ℕ where
  toFun f := push f s
  map_zero' := by simp [push]
  map_add' f g := by
    simp only [push,Pi.add_apply,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp

noncomputable def W (n : ℕ) (s : Ix) := ways n (st s)

private theorem push_W (s : Ix) (k : ℕ) : pushHom s (W k) = W (k+1) s :=
  (local_transfer s k).symm

set_option maxHeartbeats 10000000 in
private theorem vector_zero : ∀ s : Ix, balanced (fun i => level i s) 0 := by decide +kernel

theorem vector_rec (t : ℕ) (s : Ix) : balanced (fun i => W i s) t := by
  induction t generalizing s with
  | zero =>
    have h := vector_zero s
    unfold balanced W at *
    simp only [Nat.zero_add] at *
    simpa only [ways_level _ (by decide : 13 ≤ 13),ways_level _ (by decide : 12 ≤ 13),
      ways_level _ (by decide : 11 ≤ 13),ways_level _ (by decide : 10 ≤ 13),
      ways_level _ (by decide : 9 ≤ 13),ways_level _ (by decide : 8 ≤ 13),
      ways_level _ (by decide : 7 ≤ 13),ways_level _ (by decide : 6 ≤ 13),
      ways_level _ (by decide : 5 ≤ 13),ways_level _ (by decide : 4 ≤ 13)] using h
  | succ t ih =>
    have h := linear_bal (pushHom s) W t ih
    simp only [balanced,push_W] at h
    exact h

def fromMiddle (i : Fin 4) : CCol := fun r => if r=0 then 0 else if r=2 then 2 else i

def firstEquiv : Fin 4 ≃ {c : CCol // firstOK c} where
  toFun i := ⟨fromMiddle i,⟨rfl,rfl⟩⟩
  invFun c := c.val 1
  left_inv i := rfl
  right_inv c := by
    apply Subtype.ext
    funext j
    fin_cases j
    · exact c.property.1.symm
    · rfl
    · exact c.property.2.symm

def startIx (i : Fin 4) : Ix := ⟨i.val,by omega⟩

private theorem match_start : ∀ i : Fin 4, st (startIx i) = start (fromMiddle i) := by decide +kernel

def readHom : (Ix → ℕ) →+ ℕ where
  toFun f := ∑ i : Fin 4, f (startIx i)
  map_zero' := by simp
  map_add' f g := by simp [Finset.sum_add_distrib]

theorem total_read (n : ℕ) (hn : 2 ≤ n+1) : a (n+1) = readHom (W n) := by
  classical
  rw [total_eq n hn,← firstEquiv.sum_comp]
  change (∑ i : Fin 4, ways n (start (fromMiddle i))) =
    ∑ i : Fin 4, ways n (st (startIx i))
  apply Finset.sum_congr rfl
  intro i _
  rw [match_start]

private theorem read_level (n : ℕ) (hn : n ≤ 13) : readHom (W n) = readHom (level n) := by
  apply congrArg readHom
  funext i
  exact ways_level n hn i

private theorem raw_seeds : ∀ i : Fin 11, readHom (level (i.val+1)) =
    [3,40,305,1622,6868,25036,82224,250208,718536,1972132,5220384][i.val]! := by decide +kernel

theorem values : ∀ i : Fin 11, a (i.val+2) =
    [3,40,305,1622,6868,25036,82224,250208,718536,1972132,5220384][i.val]! := by
  intro i
  rw [total_read (i.val+1) (by omega),read_level _ (by omega)]
  exact raw_seeds i

private theorem scalar_zero : balanced (fun j => readHom (level (j-1))) 0 := by decide +kernel

private theorem read_initial (j : ℕ) (h : 2 ≤ j) (h' : j ≤ 14) : a j = readHom (level (j-1)) := by
  cases j with
  | zero => omega
  | succ j => exact (total_read j h).trans (read_level j (by omega))

private theorem scalar (t : ℕ) : balanced a t := by
  cases t with
  | zero =>
    have h := scalar_zero
    unfold balanced at *
    simp only [Nat.zero_add] at *
    simpa only [read_initial 13 (by decide) (by decide),read_initial 12 (by decide) (by decide),
      read_initial 11 (by decide) (by decide),read_initial 10 (by decide) (by decide),
      read_initial 9 (by decide) (by decide),read_initial 8 (by decide) (by decide),
      read_initial 7 (by decide) (by decide),read_initial 6 (by decide) (by decide),
      read_initial 5 (by decide) (by decide),read_initial 4 (by decide) (by decide)] using h
  | succ n =>
    have h := linear_bal readHom W n (vector_rec n)
    unfold balanced at *
    have e (i : ℕ) (hi : 1 ≤ i) : readHom (W (n+i)) = a (n+i+1) :=
      (total_read _ (by omega)).symm
    simpa only [e 13 (by decide),e 12 (by decide),e 11 (by decide),e 10 (by decide),
      e 9 (by decide),e 8 (by decide),e 7 (by decide),e 6 (by decide),
      e 5 (by decide),e 4 (by decide)] using h

theorem sequence_rec (n : ℕ) : (a (n+13) : ℤ) = 12*a (n+12) - 63*a (n+11) +
    190*a (n+10) - 363*a (n+9) + 456*a (n+8) - 377*a (n+7) + 198*a (n+6) -
    60*a (n+5) + 8*a (n+4) := by
  have h := scalar n
  unfold balanced at h
  omega

end SlantedGrid

namespace SlantedGrid

open OMA.S_oeis_a165386 PowerSeries

private def closedValue (n : ℕ) : ℚ :=
  (-314880 + 315315 * (2 : ℚ) ^ n - (139264 + 79785 * (2 : ℚ) ^ n) * (n : ℚ) +
        5 * (-5248 + 1323 * (2 : ℚ) ^ n) * (n : ℚ) ^ 2 - 3280 * (n : ℚ) ^ 3 -
        160 * (n : ℚ) ^ 4 - 16 * (n : ℚ) ^ 5) / 240

private theorem closedValue_step (n : ℕ) :
    (closedValue (n + 13) : ℚ) = 12 * closedValue (n + 12) -
      63 * closedValue (n + 11) + 190 * closedValue (n + 10) -
      363 * closedValue (n + 9) + 456 * closedValue (n + 8) -
      377 * closedValue (n + 7) + 198 * closedValue (n + 6) -
      60 * closedValue (n + 5) + 8 * closedValue (n + 4) := by
  simp only [closedValue, pow_add, Nat.cast_add, Nat.cast_ofNat]
  ring

theorem conclusions
    (values : ∀ i : Fin 11, a (i.val + 2) =
      [3, 40, 305, 1622, 6868, 25036, 82224, 250208, 718536, 1972132, 5220384][i.val]!)
    (rec : ∀ n : ℕ, (a (n + 13) : ℤ) =
      12 * a (n + 12) - 63 * a (n + 11) + 190 * a (n + 10) -
      363 * a (n + 9) + 456 * a (n + 8) - 377 * a (n + 7) +
      198 * a (n + 6) - 60 * a (n + 5) + 8 * a (n + 4)) :
    (∀ n : ℕ, 13 ≤ n →
      (a n : ℤ) = 12 * a (n - 1) - 63 * a (n - 2) + 190 * a (n - 3) - 363 * a (n - 4) +
        456 * a (n - 5) - 377 * a (n - 6) + 198 * a (n - 7) - 60 * a (n - 8) + 8 * a (n - 9)) ∧
    PowerSeries.mk (fun n => if n < 2 then (0 : ℚ) else (a n : ℚ)) *
        ((1 - X) ^ 6 * (1 - 2 * X) ^ 3) =
      X ^ 2 * (3 + 4 * X + 14 * X ^ 2 - 88 * X ^ 3 + 108 * X ^ 4 + 8 * X ^ 5 - 98 * X ^ 6 +
        60 * X ^ 7 + 9 * X ^ 8 - 16 * X ^ 9 + 4 * X ^ 10) ∧
    (∀ n : ℕ, 3 < n →
      (a n : ℚ) = (-314880 + 315315 * (2 : ℚ) ^ n - (139264 + 79785 * (2 : ℚ) ^ n) * (n : ℚ) +
        5 * (-5248 + 1323 * (2 : ℚ) ^ n) * (n : ℚ) ^ 2 - 3280 * (n : ℚ) ^ 3 -
        160 * (n : ℚ) ^ 4 - 16 * (n : ℚ) ^ 5) / 240) := by
  have v2 : a 2 = 3 := values ⟨0, by decide⟩
  have v3 : a 3 = 40 := values ⟨1, by decide⟩
  have v4 : a 4 = 305 := values ⟨2, by decide⟩
  have v5 : a 5 = 1622 := values ⟨3, by decide⟩
  have v6 : a 6 = 6868 := values ⟨4, by decide⟩
  have v7 : a 7 = 25036 := values ⟨5, by decide⟩
  have v8 : a 8 = 82224 := values ⟨6, by decide⟩
  have v9 : a 9 = 250208 := values ⟨7, by decide⟩
  have v10 : a 10 = 718536 := values ⟨8, by decide⟩
  have v11 : a 11 = 1972132 := values ⟨9, by decide⟩
  have v12 : a 12 = 5220384 := values ⟨10, by decide⟩
  have recQ (n : ℕ) : (a (n + 13) : ℚ) =
      12 * a (n + 12) - 63 * a (n + 11) + 190 * a (n + 10) -
      363 * a (n + 9) + 456 * a (n + 8) - 377 * a (n + 7) +
      198 * a (n + 6) - 60 * a (n + 5) + 8 * a (n + 4) := by
    exact_mod_cast rec n
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 13 := ⟨m - 13, by omega⟩
    simpa only [show n + 13 - 1 = n + 12 by omega,
        show n + 13 - 2 = n + 11 by omega,
        show n + 13 - 3 = n + 10 by omega,
        show n + 13 - 4 = n + 9 by omega,
        show n + 13 - 5 = n + 8 by omega,
        show n + 13 - 6 = n + 7 by omega,
        show n + 13 - 7 = n + 6 by omega,
        show n + 13 - 8 = n + 5 by omega,
        show n + 13 - 9 = n + 4 by omega] using rec n
  · let f : PowerSeries ℚ := PowerSeries.mk (fun n => if n < 2 then (0 : ℚ) else (a n : ℚ))
    have hf (k : ℕ) : coeff k f = if k < 2 then 0 else (a k : ℚ) := coeff_mk _ _
    have denom : f * ((1 - X) ^ 6 * (1 - 2 * X) ^ 3) =
        f - C 12 * (f * X ^ 1) + C 63 * (f * X ^ 2) - C 190 * (f * X ^ 3) +
          C 363 * (f * X ^ 4) - C 456 * (f * X ^ 5) + C 377 * (f * X ^ 6) -
          C 198 * (f * X ^ 7) + C 60 * (f * X ^ 8) - C 8 * (f * X ^ 9) := by
      simp only [map_ofNat]
      ring
    have numer : (X : PowerSeries ℚ) ^ 2 *
        (3 + 4 * X + 14 * X ^ 2 - 88 * X ^ 3 + 108 * X ^ 4 + 8 * X ^ 5 -
        98 * X ^ 6 + 60 * X ^ 7 + 9 * X ^ 8 - 16 * X ^ 9 + 4 * X ^ 10) =
        C 3 * X ^ 2 + C 4 * X ^ 3 + C 14 * X ^ 4 - C 88 * X ^ 5 +
          C 108 * X ^ 6 + C 8 * X ^ 7 - C 98 * X ^ 8 + C 60 * X ^ 9 +
          C 9 * X ^ 10 - C 16 * X ^ 11 + C 4 * X ^ 12 := by
      simp only [map_ofNat]
      ring
    change f * _ = _
    rw [denom, numer]
    apply PowerSeries.ext
    intro k
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', hf, coeff_C]
    by_cases hk : k < 13
    · interval_cases k <;> norm_num [v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 13 := ⟨k - 13, by omega⟩
      simp (disch := omega) only [show n + 13 - 1 = n + 12 by omega,
        show n + 13 - 2 = n + 11 by omega,
        show n + 13 - 3 = n + 10 by omega,
        show n + 13 - 4 = n + 9 by omega,
        show n + 13 - 5 = n + 8 by omega,
        show n + 13 - 6 = n + 7 by omega,
        show n + 13 - 7 = n + 6 by omega,
        show n + 13 - 8 = n + 5 by omega,
        show n + 13 - 9 = n + 4 by omega,
        if_pos, if_neg, add_zero, sub_zero]
      linarith only [recQ n]
  · change ∀ n, 3 < n → (a n : ℚ) = closedValue n
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hsmall : n < 13
      · interval_cases n <;> norm_num [closedValue, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 13 := ⟨n - 13, by omega⟩
        rw [recQ k, closedValue_step k,
              ih (k + 12) (by omega) (by omega),
              ih (k + 11) (by omega) (by omega),
              ih (k + 10) (by omega) (by omega),
              ih (k + 9) (by omega) (by omega),
              ih (k + 8) (by omega) (by omega),
              ih (k + 7) (by omega) (by omega),
              ih (k + 6) (by omega) (by omega),
              ih (k + 5) (by omega) (by omega),
              ih (k + 4) (by omega) (by omega)]

end SlantedGrid

theorem OMA.solution : type_of% @OMA.S_oeis_a165386.main :=
  SlantedGrid.conclusions SlantedGrid.values SlantedGrid.sequence_rec
