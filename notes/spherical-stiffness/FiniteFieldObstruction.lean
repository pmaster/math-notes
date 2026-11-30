import Mathlib

open Polynomial
namespace StiffArithmetic

/-- An ordinary root of A at which B and A' agree and are nonzero detects
the obstruction used in the finite-field differential argument. -/
theorem pole_obstruction {K L : Type*} [Field K] [Field L] [Algebra K L]
    (A B : K[X]) (z : L) (hz : aeval z A = 0)
    (hb : aeval z B = aeval z (derivative A))
    (hn : aeval z (derivative A) ≠ 0) (hsix : (6 : L) ≠ 0) :
    ¬ A ∣ (2*B + derivative A)*(B + derivative A) := by
  rintro ⟨q,he⟩
  have ev := congrArg (aeval z : K[X] →ₐ[K] L) he
  simp only [map_mul, map_add, map_ofNat, hz, zero_mul, hb] at ev
  apply (mul_ne_zero hsix (pow_ne_zero 2 hn))
  linear_combination ev

/-- A polynomial satisfying A f' − B f = c cannot divide T with derivative
−1 under these degree and pole conditions. This is the nondegenerate case of
the prime obstruction for stiffness. -/
theorem no_factor {K : Type*} [Field K] (f A B T : K[X]) (c : K)
    (hf : f ≠ 0) (hc : c ≠ 0) (ha : A ≠ 0)
    (ht : T ≠ 0) (dt : derivative T = -1)
    (bound : T.natDegree < 3*f.natDegree)
    (small : A.natDegree + B.natDegree < f.natDegree)
    (bsmall : (derivative A).natDegree ≤ B.natDegree)
    (ode : A*derivative f - B*f = C c)
    (obstruction : ¬ A ∣ (2*B + derivative A)*(B + derivative A)) :
    ¬ f ∣ T := by
  rintro ⟨g,hg⟩
  have gn : g ≠ 0 := fun e => ht (by simp [hg,e])
  have dg : derivative f*g + f*derivative g = -1 := by
    simpa [hg,derivative_mul,add_comm,mul_comm] using dt
  let Q := -(B*g + A*derivative g)
  have rel : C c*g + A = f*Q := by
    dsimp [Q]
    linear_combination -g*ode + A*dg
  have second : C c*T = Q*f^2 - A*f := by
    rw [hg]
    linear_combination f*rel
  have dsecond := congrArg derivative second
  simp only [derivative_mul,derivative_sub,derivative_C,zero_mul,zero_add,dt,
    derivative_pow, Nat.cast_ofNat, Nat.reduceSub, pow_one, map_ofNat] at dsecond
  have eqn : f*((A*derivative Q + 2*B*Q)*f + (2*C c*Q-A*(B+derivative A))) = 0 := by
    linear_combination -A*dsecond - (2*Q*f-A)*ode
  have e := (mul_eq_zero.mp eqn).resolve_left hf
  let rem := 2*C c*Q-A*(B+derivative A)
  have remdv : f ∣ rem := by
    refine ⟨-(A*derivative Q+2*B*Q), ?_⟩
    dsimp [rem]
    linear_combination e
  have dq : Q.natDegree < f.natDegree := by
    by_cases hq : Q=0
    · simp [hq]; omega
    have bd := natDegree_add_le (C c*g) A
    rw [rel,natDegree_mul hf hq,natDegree_C_mul hc] at bd
    have tt : T.natDegree = f.natDegree + g.natDegree := by rw [hg,natDegree_mul hf gn]
    omega
  have db : (A*(B+derivative A)).natDegree < f.natDegree := by
    have s1 := natDegree_mul_le (p:=A) (q:=B+derivative A)
    have s2 := natDegree_add_le B (derivative A)
    omega
  have dr : rem.natDegree < f.natDegree := by
    have s := natDegree_sub_le (2*C c*Q) (A*(B+derivative A))
    have t := natDegree_mul_le (p:=2*C c) (q:=Q)
    have zero : (2 * C c : K[X]) = C (2*c) := by rw [map_mul,map_ofNat]
    have u : (2*C c).natDegree=0 := by rw [zero,natDegree_C]
    dsimp [rem]
    omega
  have r0 : rem=0 := by
    by_contra ne
    exact (Nat.not_le_of_gt dr) (natDegree_le_of_dvd remdv ne)
  have h0 : 2*C c*Q=A*(B+derivative A) := sub_eq_zero.mp r0
  have h1 : A*derivative Q+2*B*Q=0 := by
    change (A*derivative Q+2*B*Q)*f+rem=0 at e
    rw [r0, add_zero] at e
    exact (mul_eq_zero.mp e).resolve_right hf
  have der := congrArg derivative h0
  simp only [derivative_mul,derivative_C,derivative_ofNat,zero_mul,zero_add,
    derivative_add] at der
  have last : A*((2*B+derivative A)*(B+derivative A) +
      A*(derivative B+derivative (derivative A)))=0 := by
    linear_combination 2*C c*h1 - A*der - 2*B*h0
  apply obstruction
  refine ⟨-(derivative B+derivative (derivative A)), ?_⟩
  linear_combination (mul_eq_zero.mp last).resolve_left ha

theorem frobenius_no_split {p : ℕ} [Fact p.Prime] (f A B : (ZMod p)[X]) (c : ZMod p)
    (hf : f ≠ 0) (hc : c ≠ 0) (ha : A ≠ 0)
    (bound : p < 3*f.natDegree)
    (small : A.natDegree+B.natDegree < f.natDegree)
    (bsmall : (derivative A).natDegree ≤ B.natDegree)
    (ode : A*derivative f - B*f = C c)
    (obs : ¬ A ∣ (2*B+derivative A)*(B+derivative A)) : ¬ f.Splits := by
  classical
  let T : (ZMod p)[X] := X^p-X
  have hp : p.Prime := Fact.out
  have tn : T ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero _ hp.one_lt
  have td : T.natDegree=p := FiniteField.X_pow_card_sub_X_natDegree_eq _ hp.one_lt
  have dt : derivative T = -1 := by
    simp [T,derivative_X_pow]
  have cop : IsCoprime f (derivative f) := by
    refine ⟨-(C c⁻¹)*B,C c⁻¹*A, ?_⟩
    calc
      _ = C c⁻¹*(A*derivative f-B*f) := by ring
      _ = 1 := by rw [ode,← C_mul,inv_mul_cancel₀ hc,map_one]
  intro sf
  apply no_factor f A B T c hf hc ha tn dt (by simpa only [td] using bound) small bsmall ode obs
  apply (sf.dvd_iff_roots_le_roots hf tn).mpr
  apply (Multiset.le_iff_subset (nodup_roots ((separable_def _).mpr cop))).mpr
  intro x _
  have hh := FiniteField.roots_X_pow_card_sub_X (K := ZMod p)
  simp only [ZMod.card] at hh
  change x ∈ (X^p-X : (ZMod p)[X]).roots
  rw [hh]
  exact Finset.mem_univ x




/-- A divisor of M either meets a multiple exactly or leaves at least one divisor of room. -/
theorem next_multiple {M x k : ℕ} (hx : x ∣ M) (h : k * x < M) :
    (k + 1) * x ≤ M := by
  obtain ⟨a, rfl⟩ := hx
  have hka : k < a := by
    by_contra! hka
    exact (Nat.not_le_of_lt h) (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right x hka)
  simpa [Nat.mul_comm] using Nat.mul_le_mul_right x hka

private theorem gap_ordered {M x y : ℕ} (hxy : y ≤ x)
    (hx : x = 0 ∨ x ∣ M) (hy : y = 0 ∨ y ∣ M)
    (h : 2 * (x + y) < M) : 21 * (x + y) ≤ 10 * M := by
  rcases hx with rfl | hx
  · omega
  have h3 : 3*x ≤ M := next_multiple hx (by omega : 2*x < M)
  rcases hy with rfl | hy
  · omega
  by_cases h3eq : 3*x = M
  · have h7 : 7*y ≤ M := next_multiple hy (by omega : 6*y < M)
    omega
  have h4 : 4*x ≤ M := next_multiple hx (by omega : 3*x < M)
  by_cases h4eq : 4*x = M
  · have h5 : 5*y ≤ M := next_multiple hy (by omega : 4*y < M)
    omega
  have h5 : 5*x ≤ M := next_multiple hx (by omega : 4*x < M)
  omega

/-- Zero or positive divisors of M whose sum is strictly below M/2 have sum at most 10M/21. -/
theorem divisor_sum_gap {M x y : ℕ}
    (hx : x = 0 ∨ x ∣ M) (hy : y = 0 ∨ y ∣ M)
    (h : 2 * (x + y) < M) : 21 * (x + y) ≤ 10 * M := by
  rcases le_total y x with hxy | hyx
  · exact gap_ordered hxy hx hy h
  · simpa [Nat.add_comm] using gap_ordered hyx hy hx (by simpa [Nat.add_comm] using h)

/-- The local divisibilities cannot hold simultaneously on the singular branch. -/
theorem no_divisor_pair {p n k i : ℕ} (hk : 1 ≤ k) (hp : 2*n < p-1)
    (hi : i ≤ n+k) (hgap : 10*(p-1) < 21*(n-k))
    (h0 : n-i = 0 ∨ n-i ∣ p-1) (h1 : i-k = 0 ∨ i-k ∣ p-1) : False := by
  have hu : (n-i)+(i-k) ≤ n := by omega
  have hl : n-k ≤ (n-i)+(i-k) := by omega
  have hb := divisor_sum_gap h0 h1 (by omega)
  omega


theorem divisor_pole_obstruction {F : Type*} [Field F] (A B R f g : F[X]) (c : F) (hc : c ≠ 0)
    (h6 : (6:F) ≠ 0) (hr : R.natDegree ≠ 0) (hRA : R ∣ A) (hRB : R ∣ derivative A-B)
    (ode : A*g-B*f = C c) : ¬ A ∣ (2*B+derivative A)*(B+derivative A) := by
  obtain ⟨s,hs⟩ := hRA
  obtain ⟨v,hv⟩ := hRB
  rintro ⟨u,hu⟩
  have dA : derivative A = B + R*v := by linear_combination hv
  rw [dA,hs] at hu
  have rel : 6*B^2 = R*(s*u-5*B*v-R*v^2) := by linear_combination hu
  have divis : R ∣ C (6*c^2) := by
    refine ⟨6*R*(s*g)^2-12*s*g*B*f+(s*u-5*B*v-R*v^2)*f^2, ?_⟩
    rw [map_mul, map_pow, map_ofNat, ← ode, hs]
    linear_combination (f^2)*rel
  have hd := natDegree_le_of_dvd divis (C_ne_zero.mpr (mul_ne_zero h6 (pow_ne_zero 2 hc)))
  rw [natDegree_C] at hd
  exact hr (Nat.eq_zero_of_le_zero hd)

end StiffArithmetic
