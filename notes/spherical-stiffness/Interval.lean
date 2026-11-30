import Mathlib

namespace StiffArithmetic

/-- A prime in the stated interval supplies the degree conditions for the
two branches of the quadrature obstruction. -/
theorem prime_interval_certificate {m p : ℕ} (hp : p.Prime) (hm : 11 ≤ m)
    (above : m+2 < p) (near : 41*(p-1) < 42*m) :
    let n := m/2
    let e := m%2
    let N := (p-1)/2-e
    let k := N-n
    3 < p ∧ 2*n+2*e-1 < p ∧ 1 ≤ k ∧ 2*n < p-1 ∧
      2*k+3 < n ∧ p < 3*n ∧ 10*(p-1) < 21*(n-k) := by
  obtain ⟨t,parity⟩ := hp.odd_of_ne_two (by omega)
  dsimp
  omega

/-- Only the published short-interval prime bound is needed for this tail. -/
theorem dusart_interval_suffices {m p : ℕ} (hp : p.Prime) (hm : 396741 ≤ m)
    (above : m+3 < p) (upper : 100*p < 101*(m+3)) :
    let n := m/2
    let e := m%2
    let N := (p-1)/2-e
    let k := N-n
    3 < p ∧ 2*n+2*e-1 < p ∧ 1 ≤ k ∧ 2*n < p-1 ∧
      2*k+3 < n ∧ p < 3*n ∧ 10*(p-1) < 21*(n-k) := by
  apply prime_interval_certificate hp (by omega) (by omega) (by omega)

end StiffArithmetic
