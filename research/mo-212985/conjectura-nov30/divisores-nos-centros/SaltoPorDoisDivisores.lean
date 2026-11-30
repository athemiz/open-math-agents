import Mathlib.Tactic

namespace MO212985.BalancedDivisors

/-- Two rational labels with a common denominator cannot have a positive
distance smaller than its reciprocal. Their numerators can have either sign. -/
private theorem same_label {a b M k l u v N : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) (hu : 0 < u) (hv : 0 < v)
    (da : a ∣ M) (db : b ∣ M)
    (identity : (b*k-a*l)*(u*v) = (a*b)*N)
    (near : |M*N| < u*v) : b*k = a*l := by
  obtain ⟨i, ei⟩ := da
  obtain ⟨j, ej⟩ := db
  have abpos : 0 < a*b := mul_pos ha hb
  have equal : (a*b) * ((i*k-j*l)*(u*v)) = (a*b) * (M*N) := by
    calc
      _ = (i*a*k*b-j*b*l*a)*(u*v) := by ring
      _ = M*((b*k-a*l)*(u*v)) := by rw [mul_comm i a, ← ei, mul_comm j b, ← ej]; ring
      _ = (a*b)*(M*N) := by rw [identity]; ring
  have hz := mul_left_cancel₀ (ne_of_gt abpos) equal
  rw [← hz, abs_mul, abs_of_pos (mul_pos hu hv)] at near
  have small := lt_of_mul_lt_mul_right (show |i*k-j*l| * (u*v) < 1*(u*v) by simpa using near)
    (le_of_lt (mul_pos hu hv))
  obtain ⟨low, high⟩ := abs_lt.mp small
  have z : i*k = j*l := by omega
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show M*(b*k-a*l)=0 by
    calc M*(b*k-a*l) = (i*k-j*l)*(a*b) := by
             calc _ = i*a*k*b-j*b*l*a := by rw [mul_comm i a, ← ei, mul_comm j b, ← ej]; ring
                  _ = _ := by ring
         _ = 0 := by rw [z]; ring)).resolve_left hM.ne'

/-- This arithmetic criterion applies at the first prime prefix reaching the target.
The bound on the mass still needed is enough to put it in the interpolation gap. -/
theorem crossing_bound {a b M k l u v s w delta previous : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) (hu : 0 < u) (hv : u < v)
    (da : a ∣ M) (db : b ∣ M)
    (hs : k*u = a*(8*delta-s^2)) (hw : l*v = b*(8*delta-w^2))
    (near : |M*(8*delta*(v-u)-s^2*v+w^2*u)| < u*v)
    (small : s^2*v ≤ 8*previous*(v-u)) : delta ≤ previous := by
  have ident : (b*k-a*l)*(u*v) = (a*b)*(8*delta*(v-u)-s^2*v+w^2*u) := by
    linear_combination b*v*hs - a*u*hw
  have eq := same_label ha hb hM hu (lt_trans hu hv) da db ident near
  rw [eq, sub_self, zero_mul] at ident
  have z := (mul_eq_zero.mp ident.symm).resolve_left (mul_ne_zero ha.ne' hb.ne')
  have ineq : (8*delta)*(v-u) ≤ (8*previous)*(v-u) := by
    nlinarith only [z, small, mul_nonneg (sq_nonneg w) hu.le]
  have := le_of_mul_le_mul_right ineq (sub_pos.mpr hv)
  omega

#print axioms crossing_bound

end MO212985.BalancedDivisors
