import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace OMA.S_mo_212985

private theorem middle_multiple {q n : ℕ} (lo : q < n) (hi : n < 3*q)
    (divides : q ∣ n) : n = 2*q := by
  obtain ⟨k, rfl⟩ := divides
  by_cases small : k ≤ 1
  · have := Nat.mul_le_mul_left q small
    simp at this
    omega
  by_cases big : 3 ≤ k
  · have := Nat.mul_le_mul_left q big
    omega
  have hk : k = 2 := by omega
  rw [hk, Nat.mul_comm]

/-- Inside the terminal part of a lower triangular prefix, there is exactly
one possible prime divisor of the lower prime sum. It is the midpoint. -/
theorem terminal_prime_iff_midpoint {q B t h J U : ℕ} (prime : q.Prime)
    (positive : 0 < h) (diff : h+t=B) (half : B ≤ 2*t)
    (index : J=B+t+1) (factor : h*J=2*U)
    (left : t+1<q) (right : q≤B) : q ∣ U ↔ J=2*q := by
  have above : h<q := by omega
  have qlarge : 2<q := by omega
  constructor
  · intro divides
    have prod : q ∣ h*J := by rw [factor]; exact dvd_mul_of_dvd_right divides _
    rcases prime.dvd_mul.mp prod with d | d
    · have := Nat.le_of_dvd positive d
      omega
    · exact middle_multiple (by omega) (by omega) d
  · intro eq
    have prod : q ∣ 2*U := by
      rw [← factor, eq]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    rcases prime.dvd_mul.mp prod with d | d
    · have := Nat.le_of_dvd (by decide : 0<2) d
      omega
    · exact d

private theorem no_divisor_between {q n : ℕ} (left : q<n) (right : n<2*q) :
    ¬q ∣ n := by
  intro d
  have eq := middle_multiple left (by omega) d
  omega

/-- In the same open strip the two triangular values have no prime divisor. -/
theorem terminal_prime_avoids_triangles {q t B Y Z : ℕ} (prime : q.Prime)
    (pos : 0<t) (half : B≤2*t) (left : t+1<q) (right : q<B)
    (low : 2*Y=t*(t+1)) (high : 2*Z=B*(B+1)) : ¬q ∣ Y ∧ ¬q ∣ Z := by
  constructor
  · intro d
    have prod : q ∣ t*(t+1) := by rw [← low]; exact dvd_mul_of_dvd_right d _
    rcases prime.dvd_mul.mp prod with a | a
    · have := Nat.le_of_dvd pos a
      omega
    · have := Nat.le_of_dvd (by omega : 0<t+1) a
      omega
  · intro d
    have prod : q ∣ B*(B+1) := by rw [← high]; exact dvd_mul_of_dvd_right d _
    rcases prime.dvd_mul.mp prod with a | a
    · exact no_divisor_between right (by omega) a
    · exact no_divisor_between (by omega) (by omega) a

#print axioms terminal_prime_iff_midpoint
#print axioms terminal_prime_avoids_triangles

end OMA.S_mo_212985
