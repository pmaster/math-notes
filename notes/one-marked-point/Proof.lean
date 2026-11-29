import Mathlib

/-!
# One marked point in a 132-avoiding permutation

For the lower-left threshold three, a decomposition at the maximum has 1, 1
and 2 possible left factors of sizes 0, 1 and 2. Such a short left factor
contributes no mark. Longer left factors mark the maximum. These are the
coefficient recurrences of Kitaev, Remmel and Tiefenbruck, Section 4,
https://arxiv.org/abs/1201.6243 . The rational function and recurrence
conjectures appear at https://oeis.org/A212339 .
-/
namespace OneMarkedPoint

open PowerSeries

/-- Add the three possible short left-factor lengths to an input sequence. -/
def shortBranches (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => f 0
  | 1 => f 1 + shortBranches f 0
  | 2 => f 2 + shortBranches f 1 + shortBranches f 0
  | n + 3 => f (n+3) + shortBranches f (n+2) + shortBranches f (n+1) +
      2 * shortBranches f n

noncomputable section

def shortLeft : PowerSeries ℚ := 1 + X + 2 * X^2

/-- An unmarked permutation is empty or has a short left factor and an
unmarked right factor. -/
def zeroMarks : PowerSeries ℚ := mk (shortBranches (fun n => if n = 0 then 1 else 0))

/-- If the maximum is the unique mark, the left factor is long and both
factors are unmarked. X counts the maximum. -/
def markedRoot : PowerSeries ℚ := X * ((zeroMarks - shortLeft) * zeroMarks)

/-- Coefficients of x in the source polynomials Q_{n,132}^{(0,0,3,0)}(x):
the unique mark is the maximum or lies in the right factor below a short
left branch. -/
def a : ℕ → ℚ := shortBranches (fun n => coeff n markedRoot)

private theorem shortEquation (f : ℕ → ℚ) :
    (1 - X * shortLeft) * mk (shortBranches f) = mk f := by
  let B := mk (shortBranches f)
  change (1 - X * shortLeft) * B = mk f
  have expand : (1 - X * shortLeft) * B =
      B - X*B - X*(X*B) - ((X*(X*(X*B))) + (X*(X*(X*B)))) := by
    unfold shortLeft
    ring
  rw [expand]
  ext n
  rcases n with _ | (_ | (_ | n))
  all_goals simp only [map_sub, map_add, coeff_zero_X_mul, coeff_succ_X_mul,
    B, coeff_mk, shortBranches]
  all_goals ring

theorem threshold_three :
    (1 - 2 * X)^3 * (1 + X + X^2)^3 * mk a =
      X^4 * (5 + 4 * X + 4 * X^2) := by
  let D : PowerSeries ℚ := 1 - X * shortLeft
  have hz : D * zeroMarks = 1 := by
    rw [zeroMarks]
    change (1 - X * shortLeft) * _ = _
    rw [shortEquation]
    ext n
    simp [coeff_one]
  have hb : D * mk a = markedRoot := by
    rw [a]
    change (1 - X * shortLeft) * _ = _
    rw [shortEquation]
    ext n
    simp
  have hd : (1-2*X) * (1+X+X^2) = D := by
    dsimp [D, shortLeft]
    ring
  calc
    _ = D^2 * (D * mk a) := by rw [← hd]; ring
    _ = X * ((D * zeroMarks) - D*shortLeft) * (D*zeroMarks) := by
      rw [hb, markedRoot]
      ring
    _ = _ := by rw [hz]; dsimp [D, shortLeft]; ring

end
end OneMarkedPoint

#print axioms OneMarkedPoint.threshold_three
