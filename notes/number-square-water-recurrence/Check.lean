import Mathlib.Tactic.NormNum

namespace NumberSquare

def defect (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  a n - 3*a (n-1) + 3*a (n-2) - a (n-3)

theorem first_defects (a : ℕ → ℤ) (h1 : a 1 = 0) (h2 : a 2 = 0)
    (h3 : a 3 = 0) (h4 : a 4 = 36) (h5 : a 5 = 78) (h6 : a 6 = 136) :
    defect a 4 = 36 ∧ defect a 5 = -30 ∧ defect a 6 = 10 := by
  norm_num [defect, h1, h2, h3, h4, h5, h6]

theorem original_range_fails (a : ℕ → ℤ) (h1 : a 1 = 0) (h2 : a 2 = 0)
    (h3 : a 3 = 0) (h4 : a 4 = 36) : ¬ ∀ n > 2, defect a n = 0 := by
  intro h
  have e := h 4 (by decide)
  norm_num [defect, h1, h2, h3, h4] at e

end NumberSquare
