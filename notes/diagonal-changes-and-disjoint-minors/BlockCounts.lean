import Lean.Elab.Tactic.Omega

namespace DiagonalRank

structure Block where
  size : Nat
  dimension : Nat
  independent : Bool

def shortfall (B : Block) := B.size - B.dimension
def oddTight (B : Block) : Bool := decide (B.size = B.dimension ∧ B.dimension % 2 = 1)
def good (B : Block) : Nat := (oddTight B && B.independent).toNat
def bad (B : Block) : Nat := (oddTight B && !B.independent).toNat

theorem block_bound (B : Block) :
    B.size ≤ 2*(B.dimension/2) + 2*shortfall B + good B + bad B := by
  cases B with
  | mk m q b =>
    by_cases t : m=q ∧ q%2=1 <;> cases b <;>
      simp [shortfall,good,bad,oddTight,t] <;> omega

theorem sum_bound (blocks : List Block) :
    (blocks.map Block.size).sum ≤
    2*(blocks.map (fun b => b.dimension/2)).sum + 2*(blocks.map shortfall).sum +
      (blocks.map good).sum + (blocks.map bad).sum := by
  induction blocks with
  | nil => decide
  | cons b bs ih =>
    have h := block_bound b
    simp only [List.map_cons,List.sum_cons]
    omega

theorem diagonal_rank_bound (blocks : List Block) (n d r k : Nat)
    (hN : (blocks.map Block.size).sum = 2*n)
    (matching : r = d+(blocks.map (fun b => b.dimension/2)).sum)
    (chosen : (blocks.map shortfall).sum + (blocks.map good).sum ≤ k+d)
    (coordinate : (blocks.map shortfall).sum + (blocks.map bad).sum ≤ d) :
    n ≤ r+k := by
  have bound := sum_bound blocks
  omega

end DiagonalRank
