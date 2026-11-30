import Mathlib

namespace HyperbolicContacts

/-- Points of the Poincaré unit disk for the plane of curvature `-1`. -/
abbrev Disk := {p : ℝ × ℝ // p.1 ^ 2 + p.2 ^ 2 < 1}

/-- Hyperbolic distance in the Poincaré disk. -/
noncomputable def hyperbolicDistance (p q : Disk) : ℝ :=
  Real.arcosh
    (1 + 2 * ((p.val.1 - q.val.1) ^ 2 + (p.val.2 - q.val.2) ^ 2) /
      ((1 - p.val.1 ^ 2 - p.val.2 ^ 2) * (1 - q.val.1 ^ 2 - q.val.2 ^ 2)))

/-- The signed area contribution of an oriented edge in the disk is bounded
by a function of the canonical hyperbolic distance between its endpoints. -/
theorem disk_edge (p q : Disk) :
    |2 * Real.arctan ((p.val.1*q.val.2-p.val.2*q.val.1) /
      (1-p.val.1*q.val.1-p.val.2*q.val.2))| ≤
    2 * Real.arctan (Real.sqrt ((Real.cosh (hyperbolicDistance p q)-1)/2)) := by
  obtain ⟨⟨x,y⟩,hp⟩ := p
  obtain ⟨⟨u,v⟩,hq⟩ := q
  change x^2+y^2 < 1 at hp
  change u^2+v^2 < 1 at hq
  let E := (x-u)^2+(y-v)^2
  let P := (1-x^2-y^2)*(1-u^2-v^2)
  let s := 1-x*u-y*v
  let t := x*v-y*u
  have he : 0 ≤ E := by dsimp [E]; positivity
  have hP : 0 < P := mul_pos (by linarith) (by linarith)
  have hs : 0 < s := by dsimp [s]; nlinarith [sq_nonneg (x-u), sq_nonneg (y-v)]
  have ht : t^2 ≤ E := by
    have h : 0 ≤ (1-(x^2+y^2))*E := mul_nonneg (by linarith) he
    dsimp [t,E] at *
    nlinarith [sq_nonneg (x*(x-u)+y*(y-v))]
  have hdiff : s^2-P=E-t^2 := by dsimp [s,t,P,E]; ring
  have hsq : (t/s)^2 ≤ E/P := by
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hs) hP]
    exact (mul_le_mul_of_nonneg_right ht hP.le).trans
      (mul_le_mul_of_nonneg_left (by linarith : P ≤ s^2) he)
  have ha : |t/s| ≤ Real.sqrt (E/P) := Real.le_sqrt_of_sq_le (by rwa [sq_abs])
  have har : |Real.arctan (t/s)| ≤ Real.arctan (Real.sqrt (E/P)) := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp ha
    apply abs_le.mpr
    exact ⟨by rw [← Real.arctan_neg]; exact Real.arctan_strictMono.monotone h₁,
      Real.arctan_strictMono.monotone h₂⟩
  change |2*Real.arctan (t/s)| ≤ 2*Real.arctan (Real.sqrt
    ((Real.cosh (Real.arcosh (1+2*E/P))-1)/2))
  have harg : 1 ≤ 1+2*E/P := by
    have h := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) he) hP.le
    linarith
  rw [Real.cosh_arcosh harg, show (1+2*E/P-1)/2=E/P by ring, abs_mul]
  simpa using mul_le_mul_of_nonneg_left har (by norm_num : (0:ℝ) ≤ 2)

/-- Summing oriented edge contributions also covers nonconvex boundaries. -/
theorem boundary_sum {n : ℕ} (p q : Fin n → Disk) (d : ℝ)
    (hd : ∀ i, hyperbolicDistance (p i) (q i) = d) :
    (∑ i, 2 * Real.arctan (((p i).val.1*(q i).val.2-(p i).val.2*(q i).val.1) /
      (1-(p i).val.1*(q i).val.1-(p i).val.2*(q i).val.2))) ≤
    (n : ℝ) * (2*Real.arctan (Real.sqrt ((Real.cosh d-1)/2))) := by
  calc
    _ ≤ ∑ _i : Fin n, 2*Real.arctan (Real.sqrt ((Real.cosh d-1)/2)) := by
      apply Finset.sum_le_sum
      intro i _
      simpa [hd i] using (le_abs_self _).trans (disk_edge (p i) (q i))
    _ = _ := by simp


/-- In the generic charging argument, the triangle-area to edge ratio
34/125 yields this uniform bound, including the finite constant term. -/
theorem generic_charge {n b e A L area : ℝ} (hL : 0 < L)
    (hcount : 0 ≤ 2*n-2-b) (hratio : 34*L ≤ 125*A)
    (hlower : A*(2*n-2-b) ≤ area) (hupper : area ≤ b*L)
    (hcharge : 3*e+2*b+9 ≤ 8*n) : e ≤ (1136/477:ℝ)*n := by
  have h := mul_le_mul_of_nonneg_right hratio hcount
  have z : L*(34*(2*n-2-b)) ≤ L*(125*b) := by linarith
  have hb := (mul_le_mul_iff_right₀ hL).mp z
  linarith

/-- An exact rational elimination for the triangle-square diameter.
F counts excess face sizes, Q counts square faces, and B counts boundary
vertices incident with a bounded nontriangular face. -/
theorem exceptional_charge {n b e F Q B : ℝ}
    (he : e ≤ 3*n-3-b-F) (hi : n-b+B ≤ 4*F) (hc : n-b ≤ 3*F+Q)
    (ha : 2345*(2*n-2-b)+612*Q ≤ 7445*b-138*(b-B))
    (hB : 0 ≤ B) (hn : 0 ≤ n) : e ≤ (119/50:ℝ)*n := by
  linarith

/-- Dual multipliers for a two-constraint face-count bound, retaining the
finite correction K. The variables U,V,W are the coefficients of the area
inequality, and F counts excess face sizes. -/
theorem face_dual {n b e F m U V W K x y C : ℝ}
    (hn : 0 ≤ n) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hb : x+y*U=1) (hf : m*x+y*V=1)
    (hw : 3-C ≤ x+y*W) (hk : y*K ≤ 3)
    (hcount : n ≤ b+m*F) (harea : W*n-K ≤ U*b+V*F)
    (he : e ≤ 3*n-3-b-F) : e ≤ C*n := by
  have h := add_le_add (mul_le_mul_of_nonneg_left hcount hx)
    (mul_le_mul_of_nonneg_left harea hy)
  have hid : x*(b+m*F)+y*(U*b+V*F) = b+F := by
    calc
      _ = (x+y*U)*b+(m*x+y*V)*F := by ring
      _ = _ := by rw [hb,hf]; ring
  rw [hid] at h
  have h' := mul_le_mul_of_nonneg_right hw hn
  linarith


end HyperbolicContacts
