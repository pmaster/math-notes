import Std

namespace C7Parity

/-- A source point has a neighbor in one of two reference families. -/
def supported {α : Type} (r : α → α → Prop) (family : Bool → α → Prop)
    (source : α) (label : Bool) : Prop :=
  ∃ witness, r source witness ∧ family label witness

/-- The new family has the parity of the two factor labels. -/
def productFamily {α β : Type} (left : Bool → α → Prop) (right : Bool → β → Prop)
    (label : Bool) (p : α × β) : Prop :=
  ∃ a b, (a != b) = label ∧ left a p.1 ∧ right b p.2

theorem product_support {α β : Type} (r : α → α → Prop) (s : β → β → Prop)
    (left : Bool → α → Prop) (right : Bool → β → Prop)
    (x : α) (y : β) (label : Bool) :
    supported (fun p q : α × β => r p.1 q.1 ∧ s p.2 q.2)
      (productFamily left right) (x, y) label ↔
      ∃ a b, (a != b) = label ∧ supported r left x a ∧ supported s right y b := by
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, a, b, parity, hl, hr⟩
    exact ⟨a, b, parity, ⟨u, hu, hl⟩, ⟨v, hv, hr⟩⟩
  · rintro ⟨a, b, parity, ⟨u, hu, hl⟩, ⟨v, hv, hr⟩⟩
    exact ⟨(u,v), ⟨hu,hv⟩, a,b,parity,hl,hr⟩

structure Mask where
  neutral : Bool
  active : Bool

def merge (u v : Mask) : Mask :=
  ⟨(u.neutral && v.neutral) || (u.active && v.active),
   (u.neutral && v.active) || (u.active && v.neutral)⟩

def live (u : Mask) : Int := if u.neutral || u.active then 1 else 0

def single (u : Mask) : Int := if u.neutral != u.active then 1 else 0

def sign (u : Mask) : Int := (if u.neutral then 1 else 0) - (if u.active then 1 else 0)

theorem statistics_multiply (u v : Mask) :
    live (merge u v) = live u * live v ∧
    single (merge u v) = single u * single v ∧
    sign (merge u v) = sign u * sign v := by
  rcases u with ⟨a,b⟩
  rcases v with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem outside_neutral (u : Mask) :
    2 * (if u.neutral then (0 : Int) else 1) =
      2 * (1 - live u) + single u - sign u := by
  rcases u with ⟨a,b⟩
  cases a <;> cases b <;> decide

#print axioms product_support
#print axioms statistics_multiply
#print axioms outside_neutral

end C7Parity
