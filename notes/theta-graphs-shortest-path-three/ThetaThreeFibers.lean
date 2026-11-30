import Mathlib

/-! The combinatorial part of the prefix-reversal grouping. The cut is
computed on the actual list, even when B is itself a prefix sum. -/
namespace Theta3Fibers

def cut (B : ℕ) : List ℕ → Option (List ℕ × ℕ × List ℕ)
  | [] => none
  | x::xs =>
    if B ≤ x then some ([],x,xs)
    else (cut (B-x) xs).map fun (A,y,R) => (x::A,y,R)

theorem cut_intro (A : List ℕ) (x : ℕ) (R : List ℕ) (B : ℕ)
    (h₁ : A.sum < B) (h₂ : B ≤ A.sum+x) :
    cut B (A++x::R) = some (A,x,R) := by
  induction A generalizing B with
  | nil => simp_all [cut]
  | cons y A ih =>
    simp only [List.sum_cons] at h₁ h₂
    have h : ¬ B ≤ y := by omega
    have hr := ih (B-y) (by omega) (by omega)
    simp [cut,h,hr]

theorem cut_spec (I A : List ℕ) (x : ℕ) (R : List ℕ) (B : ℕ)
    (hB : 0 < B) (hcut : cut B I = some (A,x,R)) :
    I=A++x::R ∧ A.sum<B ∧ B≤A.sum+x := by
  induction I generalizing A x R B with
  | nil => simp [cut] at hcut
  | cons y ys ih =>
    by_cases h : B ≤ y
    · simp [cut,h] at hcut
      obtain ⟨rfl,rfl,rfl⟩ := hcut
      simp_all
    · cases hc : cut (B-y) ys with
      | none => simp [cut,h,hc] at hcut
      | some row =>
        rcases row with ⟨P,z,T⟩
        simp [cut,h,hc] at hcut
        obtain ⟨rfl,rfl,rfl⟩ := hcut
        obtain ⟨hI,hleft,hright⟩ := ih P z T (B-y) (by omega) hc
        simp only [List.cons_append, List.cons.injEq, true_and, List.sum_cons]
        exact ⟨hI,by omega,by omega⟩

def foldPrefix (B : ℕ) (I : List ℕ) : List ℕ :=
  match cut B I with
  | none => I
  | some (A,x,R) => x::(A.reverse++R)

/-- An incoming ordering H has first part at most its cut remainder and
reversing the prefix through its crossing part gives the donor I. -/
def Incoming (B : ℕ) (I H : List ℕ) : Prop :=
  ∃ P z R, cut B H=some (P,z,R) ∧
    H.headD 0 ≤ P.sum+z-B ∧ foldPrefix B H=I

/-- An actual cut source exists for precisely the complete parts after B
whose right endpoints lie strictly before B+x. A is the donor's list of
parts after its first part and before the chosen whole part. -/
theorem incoming_iff (B x : ℕ) (xs H : List ℕ) (hB : 0 < B) :
    Incoming B (x::xs) H ↔ ∃ A y R,
      xs=A++y::R ∧ B ≤ x+A.sum ∧ x+A.sum+y < B+x ∧
      H=y::(A.reverse++x::R) := by
  constructor
  · rintro ⟨P,z,R,hcut,hweak,hfold⟩
    obtain ⟨hI,hleft,hright⟩ := cut_spec H P z R B hB hcut
    cases P with
    | nil =>
      simp only [List.nil_append] at hI
      subst H
      simp only [List.headD_cons,List.sum_nil,zero_add] at hweak hright
      omega
    | cons y Q =>
      simp only [foldPrefix,hcut,List.reverse_cons,List.append_assoc,
        List.singleton_append,List.cons.injEq] at hfold
      obtain ⟨rfl,hxs⟩ := hfold
      simp only [List.cons_append] at hI
      rw [hI] at hweak
      simp only [List.headD_cons,List.sum_cons] at hweak hleft hright
      refine ⟨Q.reverse,y,R,hxs.symm,?_,?_,?_⟩
      · simp only [List.sum_reverse]
        omega
      · simp only [List.sum_reverse]
        omega
      · simpa using hI
  · rintro ⟨A,y,R,rfl,hlo,hhi,rfl⟩
    have hpre : (y::A.reverse).sum < B := by simpa [add_comm] using (show y+A.sum < B by omega)
    have hpost : B ≤ (y::A.reverse).sum+x := by simp; omega
    have hc := cut_intro (y::A.reverse) x R B hpre hpost
    simp only [List.cons_append] at hc
    refine ⟨y::A.reverse,x,R,hc,?_,?_⟩
    · simp only [List.headD_cons,List.sum_cons,List.sum_reverse]
      omega
    · simp [foldPrefix,hc,List.append_assoc]

/-- The first reversal has distinct sources for distinct receiver prefixes.
This holds even when part sizes repeat. -/
theorem occurrence_unique (B x y z : ℕ) (A C R T : List ℕ)
    (h₁ : B ≤ x+A.sum) (h₂ : x+A.sum+y < B+x)
    (h₃ : B ≤ x+C.sum) (h₄ : x+C.sum+z < B+x)
    (heq : y::(A.reverse++x::R)=z::(C.reverse++x::T)) :
    y=z ∧ A=C ∧ R=T := by
  have hp : ∀ (D : List ℕ) (w : ℕ), B ≤ x+D.sum → x+D.sum+w < B+x →
      (w::D.reverse).sum < B ∧ B ≤ (w::D.reverse).sum+x := by
    intro D w hl hh
    simp
    omega
  obtain ⟨hpl,hpr⟩ := hp A y h₁ h₂
  obtain ⟨hql,hqr⟩ := hp C z h₃ h₄
  have hP := cut_intro (y::A.reverse) x R B hpl hpr
  have hQ := cut_intro (z::C.reverse) x T B hql hqr
  simp only [List.cons_append] at hP hQ
  rw [heq,hQ] at hP
  simpa [eq_comm,and_assoc] using hP

/-- When the remainder is less than both prefix endpoints, reversing twice
uses the same crossing prefix. This handles the additional empty-group
transfer and proves that a recipient has at most one such source. -/
theorem fold_pair (B y x : ℕ) (A R : List ℕ)
    (h₁ : y+A.sum<B) (h₂ : x+A.sum<B) (h₃ : B≤y+A.sum+x) :
    foldPrefix B (y::(A++x::R))=x::(A.reverse++y::R) ∧
    foldPrefix B (x::(A.reverse++y::R))=y::(A++x::R) := by
  have hP := cut_intro (y::A) x R B (by simpa) (by simpa)
  have hQ := cut_intro (x::A.reverse) y R B (by simpa) (by simp; omega)
  simp only [List.cons_append] at hP hQ
  simp [foldPrefix,hP,hQ,List.append_assoc]

/-- For a singleton-first ordering the second reversal acts on the tail,
leaving the leading one fixed. The new marked prefix ends in two. -/
theorem singleton_reverse (B L : ℕ) (A R : List ℕ)
    (h₁ : 1+2+A.sum<B) (h₂ : B≤1+2+A.sum+L) :
    1::foldPrefix (B-1) (2::(A++L::R)) = 1::L::(A.reverse++2::R) := by
  have hc := cut_intro (2::A) L R (B-1) (by simp; omega) (by simp; omega)
  simp only [List.cons_append] at hc
  simp [foldPrefix,hc,List.append_assoc]

def endsInTwo (I : List ℕ) (n : ℕ) : Prop :=
  ∃ A R, I=A++2::R ∧ n=A.sum+2

/-- A marked end of size n determines both sides of the singleton source's
reversed prefix, hence at most one source can give the same remainder. -/
theorem endsInTwo_unique (A C R T : List ℕ) (n : ℕ)
    (h : A++2::R=C++2::T) (ha : n=A.sum+2) (hc : n=C.sum+2) :
    A=C ∧ R=T := by
  have hA := cut_intro A 2 R n (by omega) (by omega)
  have hC := cut_intro C 2 T n (by omega) (by omega)
  rw [h,hC] at hA
  simpa [eq_comm] using hA

/-- The gap hypothesis of the singleton-group inequality follows from
prefix sums alone. It even holds for lists containing zero parts. -/
theorem endsInTwo_gap (I : List ℕ) (n : ℕ) (h : endsInTwo I n) :
    ¬ endsInTwo I (n+1) := by
  obtain ⟨A,R,hI,hn⟩ := h
  rintro ⟨C,T,hI',hn'⟩
  have ha := cut_intro A 2 R n (by omega) (by omega)
  have hc := cut_intro C 2 T n (by omega) (by omega)
  rw [← hI] at ha
  rw [← hI',ha] at hc
  simp only [Option.some.injEq,Prod.mk.injEq,true_and] at hc
  rw [hc.1] at hn
  omega

/-- A receiving prefix of size B+1 ending in two forces cut offset one. -/
theorem one_before_two (I : List ℕ) (B : ℕ) (h : endsInTwo I (B+1)) :
    ∃ A R, cut B I=some (A,2,R) ∧ B=A.sum+1 := by
  obtain ⟨A,R,rfl,he⟩ := h
  exact ⟨A,R,cut_intro A 2 R B (by omega) (by omega),by omega⟩

end Theta3Fibers

#print axioms Theta3Fibers.incoming_iff
#print axioms Theta3Fibers.occurrence_unique
#print axioms Theta3Fibers.fold_pair
#print axioms Theta3Fibers.singleton_reverse
#print axioms Theta3Fibers.endsInTwo_unique
#print axioms Theta3Fibers.endsInTwo_gap
#print axioms Theta3Fibers.one_before_two
