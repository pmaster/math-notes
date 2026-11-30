import Mathlib

/-! A palette for a complete multipartite torso with private pendant copies.
    Internal edges all require distinct colors and conflict with every pendant.
    Pendant colors may be reused between different base vertices in the same part.
    The numerical corollary proves the 9Δ/2 bound for octahedral torsos. -/

namespace StrongMinorTorso

inductive Copy (I V : Type*) (m : ℕ) (p : I → V → ℕ)
  | core (e : Fin m)
  | pendant (i : I) (v : V) (e : Fin (p i v))

namespace Copy

variable {I V : Type*} {m : ℕ} {p : I → V → ℕ}

def Conflict : Copy I V m p → Copy I V m p → Prop
  | .core a, .core b => a ≠ b
  | .core _, .pendant .. => True
  | .pendant .., .core _ => True
  | .pendant i v a, .pendant j w b => i ≠ j ∨ (v = w ∧ a.val ≠ b.val)

def color (cap : I → ℕ) (h : ∀ i v, p i v ≤ cap i) :
    Copy I V m p → Fin m ⊕ (Σ i, Fin (cap i))
  | .core e => .inl e
  | .pendant i v e => .inr ⟨i, ⟨e.val, lt_of_lt_of_le e.isLt (h i v)⟩⟩

theorem color_proper (cap : I → ℕ) (h : ∀ i v, p i v ≤ cap i)
    {e f : Copy I V m p} (bad : e.Conflict f) : color cap h e ≠ color cap h f := by
  cases e with
  | core a => cases f with
    | core b => exact fun eq => bad (Sum.inl.inj eq)
    | pendant j w b => simp [color]
  | pendant i v a => cases f with
    | core b => simp [color]
    | pendant j w b =>
      intro eq
      have pair := Sum.inr.inj eq
      have parts : i = j := congrArg Sigma.fst pair
      subst j
      have vals : a.val = b.val := congrArg (fun s : Σ i, Fin (cap i) => s.2.val) pair
      rcases bad with h₁ | ⟨_, h₂⟩
      · exact h₁ rfl
      · exact h₂ vals

theorem exists_fin_coloring [Fintype I] (cap : I → ℕ) (h : ∀ i v, p i v ≤ cap i) :
    ∃ f : Copy I V m p → Fin (m + ∑ i, cap i),
      ∀ e e', e.Conflict e' → f e ≠ f e' := by
  classical
  let equiv := Fintype.equivFinOfCardEq (α := Fin m ⊕ (Σ i, Fin (cap i)))
    (n := m + ∑ i, cap i) (by simp)
  exact ⟨fun e => equiv (color cap h e),
    fun _ _ hbad => fun heq => color_proper cap h hbad (equiv.injective heq)⟩

/-- The chosen maximum in each part, together with all core copies, is a clique. -/
def cliqueRep (v : I → V) : Fin m ⊕ (Σ i, Fin (p i (v i))) → Copy I V m p
  | .inl e => .core e
  | .inr ⟨i, a⟩ => .pendant i (v i) a

theorem cliqueRep_conflict (v : I → V) {a b : Fin m ⊕ (Σ i, Fin (p i (v i)))}
    (ne : a ≠ b) : (cliqueRep v a).Conflict (cliqueRep v b) := by
  cases a with
  | inl x => cases b with
    | inl y => exact fun eq => ne (congrArg Sum.inl eq)
    | inr y => cases y; trivial
  | inr x => obtain ⟨i, x⟩ := x; cases b with
    | inl y => trivial
    | inr y =>
      obtain ⟨j, y⟩ := y
      by_cases eq : i = j
      · subst j
        right
        refine ⟨rfl, fun hxy => ne ?_⟩
        have : x = y := Fin.ext hxy
        subst y
        rfl
      · exact Or.inl eq

theorem palette_lower_bound [Fintype I] (v : I → V) (n : ℕ)
    (f : Copy I V m p → Fin n)
    (hf : ∀ e e', e.Conflict e' → f e ≠ f e') : m + ∑ i, p i (v i) ≤ n := by
  classical
  let g := f ∘ cliqueRep (m := m) (p := p) v
  have hg : Function.Injective g := by
    intro a b hab
    by_contra ne
    exact hf _ _ (cliqueRep_conflict v ne) hab
  simpa using Fintype.card_le_of_injective g hg

end Copy

theorem octahedron_palette_bound {m D : ℕ} {p d : Fin 3 → Bool → ℕ}
    (handshake : 2 * m = ∑ i, (d i false + d i true))
    (degrees : ∀ i v, p i v + d i v ≤ D) :
    2 * (m + ∑ i, max (p i false) (p i true)) ≤ 9 * D := by
  have pair (i : Fin 3) : d i false + d i true + 2 * max (p i false) (p i true) ≤ 3 * D := by
    have hf := degrees i false
    have ht := degrees i true
    omega
  have h₀ := pair 0
  have h₁ := pair 1
  have h₂ := pair 2
  simp only [Fin.sum_univ_three] at handshake ⊢
  omega

theorem octahedron_strong_coloring {m D : ℕ} {p d : Fin 3 → Bool → ℕ}
    (handshake : 2 * m = ∑ i, (d i false + d i true))
    (degrees : ∀ i v, p i v + d i v ≤ D) :
    ∃ c, 2*c ≤ 9*D ∧ ∃ f : Copy (Fin 3) Bool m p → Fin c,
      ∀ e e', e.Conflict e' → f e ≠ f e' := by
  let cap (i : Fin 3) := max (p i false) (p i true)
  refine ⟨m + ∑ i, cap i, octahedron_palette_bound handshake degrees, ?_⟩
  apply Copy.exists_fin_coloring
  intro i v
  cases v with
  | false => exact le_max_left _ _
  | true => exact le_max_right _ _

end StrongMinorTorso
