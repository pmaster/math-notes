import Mathlib

namespace StrongWitness

abbrev ends : Fin 16 → Fin 9 × Fin 9 :=
  ![(0,2),(0,4),(0,6),(0,7),(0,8),(1,2),(1,3),(1,6),(1,7),(1,8),(2,3),(2,4),(3,4),(5,6),(3,5),(4,5)]
abbrev adjacent (u v : Fin 9) : Bool := decide (∃ t : Fin 16, ends t = (u,v) ∨ ends t = (v,u))
abbrev linked (u v : Fin 9) : Bool := (u == v) || adjacent u v
abbrev conflict (i j : Fin 16) : Bool :=
  linked (ends i).1 (ends j).1 || linked (ends i).1 (ends j).2 ||
  linked (ends i).2 (ends j).1 || linked (ends i).2 (ends j).2

def wt (D : ℕ) : Fin 16 → ℕ :=
  ![1,1,1,D-4,1,1,1,1,1,D-4,(D-1)/2,(D-2)/2,(D-2)/2,D-2,1,1]
abbrev qtype (i : Fin 14) : Fin 16 := i.castLE (by decide)
def key : Fin 16 → Fin 14 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,3,8]
theorem distinct_anchors : ∀ i j, conflict i j = true → key i = key j → i = j := by decide +kernel
theorem core_clique : ∀ i j : Fin 14, conflict (qtype i) (qtype j) = true := by decide +kernel
theorem key_core : ∀ i : Fin 14, key (qtype i) = i := by decide

set_option maxRecDepth 12000 in
theorem mass (D : ℕ) (hD : 5 ≤ D) : (∑ i : Fin 14, wt D (qtype i)) = 9*D/2-5 := by
  simp [Fin.sum_univ_succ, wt, qtype, Fin.castLE, Fin.succ]
  obtain ⟨k, hk⟩ : ∃ k, D = 2*k+5 ∨ D = 2*k+6 := ⟨(D-5)/2, by omega⟩
  rcases hk with e|e <;> subst D <;> omega

theorem dominates (D : ℕ) (hD : 5 ≤ D) (i : Fin 16) : wt D i ≤ wt D (qtype (key i)) := by
  fin_cases i <;> simp [wt, qtype, key, Fin.castLE] <;> omega

/-- The minimum number of colors of the indicated edge copies. An element
of the sigma type picks one support edge and one of its parallel copies. -/
theorem index_exact (D : ℕ) (hD : 5 ≤ D) (c : ℕ) :
    (∃ f : (Σ i : Fin 16, Fin (wt D i)) → Fin c,
      ∀ x y, x ≠ y → conflict x.1 y.1 = true → f x ≠ f y) ↔ 9*D/2-5 ≤ c := by
  classical
  let C := Σ i : Fin 14, Fin (wt D (qtype i))
  have card : Fintype.card C = 9*D/2-5 := by simpa [C] using mass D hD
  constructor
  · rintro ⟨f,hf⟩
    let inc (x : C) : Σ i : Fin 16, Fin (wt D i) := ⟨qtype x.1,x.2⟩
    have inject : Function.Injective inc := by
      intro x y he
      obtain ⟨i,a⟩ := x
      obtain ⟨j,b⟩ := y
      have eq : i=j := Fin.ext (congrArg (fun z => z.1.val) he)
      subst j
      have hv := congrArg (fun z => z.2.val) he
      exact congrArg (Sigma.mk i) (Fin.ext hv)
    have inj : Function.Injective (f ∘ inc) := by
      intro x y equ
      by_contra ne
      exact hf (inc x) (inc y) (inject.ne ne) (core_clique x.1 y.1) equ
    simpa [card] using Fintype.card_le_of_injective _ inj
  · intro h
    have le : Fintype.card C ≤ c := card ▸ h
    let code (x : Σ i : Fin 16, Fin (wt D i)) : C :=
      ⟨key x.1, Fin.castLE (dominates D hD x.1) x.2⟩
    refine ⟨fun x => Fin.castLE le ((Fintype.equivFin C) (code x)), ?_⟩
    intro x y ne bad he
    have ce : code x = code y := (Fintype.equivFin C).injective (Fin.ext (congrArg (fun z : Fin c => z.val) he))
    obtain ⟨i,a⟩ := x
    obtain ⟨j,b⟩ := y
    have ij := distinct_anchors i j bad (congrArg Sigma.fst ce)
    subst j
    exact ne (congrArg (Sigma.mk i) (Fin.ext (congrArg (fun z => z.2.val) ce)))

def degree (D : ℕ) (x : Fin 9) : ℕ :=
  ∑ i : Fin 16, if (ends i).1 = x ∨ (ends i).2 = x then wt D i else 0

theorem positive (D : ℕ) (hD : 5 ≤ D) (i : Fin 16) : 0 < wt D i := by
  fin_cases i <;> simp [wt] <;> omega

theorem maximum_degree (D : ℕ) (hD : 5 ≤ D) :
    degree D 0 = D ∧ ∀ x, degree D x ≤ D := by
  constructor
  · simp [degree,Fin.sum_univ_succ,wt,ends]
    omega
  · intro x
    fin_cases x <;> simp [degree,Fin.sum_univ_succ,wt,ends] <;> omega

#print axioms index_exact
#print axioms maximum_degree
end StrongWitness
