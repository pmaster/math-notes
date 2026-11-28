import Mathlib

namespace TernaryCaps

def exceptional (a b c : ℤ) : ℤ :=
  if (c - b) % 3 = 0 then a else if (c - b) % 3 = 1 then b else c

private theorem slope_nonneg (e x y : ℤ) (hs : e + x + y = 2)
    (hxy : x % 3 = y % 3) : 0 ≤ e^2 + x^2 + y^2 - e - 2 := by
  have he : 0 ≤ e * (e - 1) := by
    rcases le_or_gt e 0 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hsq (z : ℤ) (hn : z ≠ 0) : 1 ≤ z^2 := by
    have := sq_pos_of_ne_zero hn
    omega
  have hthree (z : ℤ) (hn : z ≠ 0) (hz : z % 3 = 0) : 2 ≤ z^2 := by
    rcases (show z ≤ -3 ∨ 3 ≤ z by omega) with h | h
    · nlinarith [sq_nonneg (z + 2)]
    · nlinarith [sq_nonneg (z - 2)]
  by_cases hx : x = 0
  · subst x
    by_cases hy : y = 0
    · subst y
      have heq : e = 2 := by omega
      norm_num [heq]
    · nlinarith [hthree y hy (by omega)]
  · by_cases hy : y = 0
    · subst y; nlinarith [hthree x hx (by omega)]
    · nlinarith [hsq x hx, hsq y hy]

/-- A uniform inequality for all ternary slice profiles of size 2 modulo 3,
after subtracting their common integral center. -/
theorem centered_profile (a b c D : ℤ) (hab : a ≤ b) (hbc : b ≤ c)
    (hD : c ≤ D) (hs : a + b + c = 2) :
    0 ≤ D * (a^2 + b^2 + c^2 - exceptional a b c - 2) + 3*a*b*c := by
  let r := c - b
  have hr : 0 ≤ r := by dsimp [r]; omega
  have hc : 1 ≤ c := by omega
  have hrc : 2*r ≤ 3*c-2 := by dsimp [r]; omega
  have hb : b = c-r := by dsimp [r]; ring
  have ha : a = 2-2*c+r := by dsimp [r]; omega
  by_cases h0 : r % 3 = 0
  · have he : exceptional a b c = a := by simp [exceptional, ← show r = c-b from rfl, h0]
    rw [he]
    have slope := slope_nonneg a b c hs (by dsimp [r] at h0; omega)
    have hpos : 0 ≤ r*(3*c-r-3) := by
      by_cases h : r=0
      · simp [h]
      · exact mul_nonneg hr (by omega)
    have hbase := mul_nonneg (show 0 ≤ c by omega) hpos
    have hmore := mul_nonneg (sub_nonneg.mpr hD) slope
    rw [ha, hb] at hmore ⊢
    nlinarith only [hbase, hmore]
  · by_cases h1 : r % 3 = 1
    · have he : exceptional a b c = b := by simp [exceptional, ← show r = c-b from rfl, h1]
      rw [he]
      have slope := slope_nonneg b a c (by omega) (by dsimp [r] at h1; omega)
      have hbase := mul_nonneg (show 0 ≤ c by omega)
        (mul_nonneg (show 0 ≤ r-1 by omega) (show 0 ≤ 3*c-r-2 by omega))
      have hmore := mul_nonneg (sub_nonneg.mpr hD) slope
      rw [ha, hb] at hmore ⊢
      nlinarith only [hbase, hmore]
    · have he : exceptional a b c = c := by simp [exceptional, ← show r = c-b from rfl, h0, h1]
      rw [he]
      have slope := slope_nonneg c a b (by omega) (by dsimp [r] at h0 h1; omega)
      have hu : r ≤ (r-1)*(3*c-r-2) := by
        have h1' : 1 ≤ r-1 := by omega
        have h2' : r ≤ 3*c-r-2 := by omega
        nlinarith [mul_nonneg (sub_nonneg.mpr h1') (show 0 ≤ 3*c-r-2 by omega)]
      have hbase := mul_nonneg (show 0 ≤ c by omega) (sub_nonneg.mpr hu)
      have hmore := mul_nonneg (sub_nonneg.mpr hD) slope
      rw [ha, hb] at hmore ⊢
      nlinarith only [hbase, hmore]

#print axioms centered_profile

/-- Twice the affine combination of the pair, triple and central counts,
with the constant removed. -/
def rawScore (s D x y z e : ℤ) : ℤ :=
  x*(x-1)*(x-2) + y*(y-1)*(y-2) + z*(z-1)*(z-2)
    - (3*s-D)*(x*(x-1)+y*(y-1)+z*(z-1)) - D*e

theorem raw_profile (s D x y z : ℤ) (hxy : x ≤ y) (hyz : y ≤ z)
    (hm : z ≤ s+D) (hs : x+y+z=3*s+2) :
    rawScore s D s s (s+2) (s+2) ≤ rawScore s D x y z (exceptional x y z) := by
  have h := centered_profile (x-s) (y-s) (z-s) D (by omega) (by omega)
    (by omega) (by omega)
  have he : exceptional (x-s) (y-s) (z-s) = exceptional x y z - s := by
    unfold exceptional
    rw [show z-s-(y-s) = z-y by ring]
    split <;> first | rfl | (split <;> rfl)
  rw [he] at h
  unfold rawScore
  have hz : z = 3*s+2-x-y := by omega
  generalize exceptional x y z = e at h ⊢
  rw [hz] at h ⊢
  nlinarith only [h]

#print axioms raw_profile

end TernaryCaps
