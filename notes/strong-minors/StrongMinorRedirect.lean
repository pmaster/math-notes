import Mathlib

/-! Choosing the heads of virtual edges with a fixed capacity at each vertex.
    The hypothesis is the edge-count inequality for all edge subsets.
    When virtual edges form a planar simple graph the capacity can be three. -/

namespace StrongMinorRedirect

open Finset

theorem capacity_orientation {E V : Type*} [Fintype E] [DecidableEq V]
    (ends : E → Finset V) (s : ℕ)
    (density : ∀ A : Finset E, A.card ≤ (A.biUnion ends).card * s) :
    ∃ head : E → V, (∀ e, head e ∈ ends e) ∧
      ∀ v : V, (Finset.univ.filter fun e => head e = v).card ≤ s := by
  classical
  let slots (e : E) := (ends e).product (Finset.univ : Finset (Fin s))
  have union_slots (A : Finset E) :
      A.biUnion slots = (A.biUnion ends).product (Finset.univ : Finset (Fin s)) := by
    ext p
    simp [slots]
  obtain ⟨select, inj, valid⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective slots).mp
    (fun A => by rw [union_slots]; simpa using density A)
  refine ⟨fun e => (select e).1, fun e => (Finset.mem_product.mp (valid e)).1, ?_⟩
  intro v
  let fibers := Finset.univ.filter fun e : E => (select e).1 = v
  let slot (a : ↥fibers) : Fin s := (select a.val).2
  have hslot : Function.Injective slot := by
    intro a b eq
    apply Subtype.ext
    apply inj
    have ha : (select a.val).1 = v := (Finset.mem_filter.mp a.property).2
    have hb : (select b.val).1 = v := (Finset.mem_filter.mp b.property).2
    exact Prod.ext (ha.trans hb.symm) eq
  change fibers.card ≤ s
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective slot hslot

/-- Enlarging the endpoint set of each label while preserving the witness adjacency
    preserves all conflicts. A private pendant endpoint can simply be omitted
    from the old base endpoint set. -/
def Conflict {L V : Type*} (base : L → Set V) (adj : V → V → Prop) (a b : L) : Prop :=
  a ≠ b ∧ ∃ x ∈ base a, ∃ y ∈ base b, x = y ∨ adj x y

theorem pullback_coloring {L V C : Type*} {base actual : L → Set V}
    {virtual real : V → V → Prop} (grows : ∀ a, base a ⊆ actual a)
    (connectors : ∀ {x y}, virtual x y → real x y) (color : L → C)
    (proper : ∀ {a b}, Conflict actual real a b → color a ≠ color b) :
    ∀ {a b}, Conflict base virtual a b → color a ≠ color b := by
  rintro a b ⟨ne, x, hx, y, hy, hxy⟩
  exact proper ⟨ne, x, grows a hx, y, grows b hy, hxy.imp_right connectors⟩

end StrongMinorRedirect
