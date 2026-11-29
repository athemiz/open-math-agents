import MassAtEveryCut
import MinTriangular

namespace OMA.S_mo_212985.GenuineModulus

open Progress

private def lowerDisc (b : ℕ) : ℕ := 4*(b*(b+1)-2*mass b)+1

private theorem small {b t : ℕ} (hb : b < 256)
    (eqn : 2*mass b+t*(t+1)=b*(b+1)) (semi : (mass b).primeFactorsList.length=2) :
    False := by
  have table : ∀ n : Fin 256, (mass n).primeFactorsList.length=2 →
      (lowerDisc n).sqrt ^ 2 ≠ lowerDisc n := by decide +kernel
  have sq : lowerDisc b = (2*t+1)^2 := by
    unfold lowerDisc
    rw [← eqn, Nat.add_sub_cancel_left]
    ring
  have fail := table ⟨b,hb⟩ semi
  change (lowerDisc b).sqrt ^ 2 ≠ lowerDisc b at fail
  simp [sq] at fail

/-- With the official sums, every lower triangular coincidence with semiprime
lower prime mass already has the size bounds needed by the arithmetic obstruction. -/
theorem genuine_geometry {b t m n : ℕ}
    (lower : total t = others b) (hp : primes b = (m : ℤ)*n)
    (hm : m.Prime) (hn : n.Prime) :
    4 < b-t ∧ 3*(b-t) < b+t+1 ∧
    2*mass b = (b-t)*(b+t+1) ∧ primes b < total t := by
  have hmprod : mass b = m*n := by
    rw [official_mass] at hp
    exact_mod_cast hp
  have eqZ : 2*(mass b : ℤ) + (t : ℤ)*(t+1) = (b : ℤ)*(b+1) := by
    nlinarith only [partition (b : ℤ), official_mass b, lower, twice_total t, twice_total b]
  have eqn : 2*mass b+t*(t+1)=b*(b+1) := by exact_mod_cast eqZ
  have large : 256 ≤ b := by
    by_contra! hb
    have len := (Nat.perm_primeFactorsList_mul hm.ne_zero hn.ne_zero).length_eq
    rw [Nat.primeFactorsList_prime hm, Nat.primeFactorsList_prime hn] at len
    exact small hb eqn (by simpa [hmprod] using len)
  have lower_mass := mass_gt_four_mul b (by omega)
  have upper_mass := TerminalPrimePower.prime_sum_le_square_over (p := b) (c := 4)
    (by omega) (by simpa using large)
  rw [official_mass] at upper_mass
  norm_num1 at upper_mass
  have tb : t < b := by
    by_contra! no
    have hmul : b*(b+1) ≤ t*(t+1) := Nat.mul_le_mul no (Nat.succ_le_succ no)
    omega
  have facZ : 2*(mass b : ℤ) = ((b : ℤ)-t)*(b+t+1) := by nlinarith only [eqZ]
  have fac : 2*mass b=(b-t)*(b+t+1) := by
    exact_mod_cast (show 2*(mass b : ℤ) = ((b-t : ℕ) : ℤ)*(b+t+1) by
      rw [Nat.cast_sub tb.le]; exact facZ)
  have hlarge : 4 < b-t := by
    by_contra! hs
    have hmul := Nat.mul_le_mul hs (show b+t+1 ≤ 2*b by omega)
    omega
  have bt : b < 2*t := by
    by_contra! smallt
    have prod := Nat.mul_le_mul smallt (Nat.succ_le_succ tb.le)
    have prodZ : 2*(t : ℤ)*((t : ℤ)+1) ≤ (b : ℤ)*(b+1) := by exact_mod_cast prod
    have lb : (256 : ℤ) ≤ b := by exact_mod_cast large
    nlinarith only [prodZ, upper_mass, eqZ, lb]
  refine ⟨hlarge, by omega, fac, ?_⟩
  rw [official_mass]
  have lb : (256 : ℤ) ≤ b := by exact_mod_cast large
  nlinarith only [eqZ, twice_total t, upper_mass, lb]

/-- The triangular nonprime prefix is the least triangular representative in
its residue class modulo the genuine lower prime sum, at every height. -/
theorem genuine_least_triangle {b t m n r : ℕ}
    (lower : total t = others b) (hp : primes b = (m : ℤ)*n)
    (hm : m.Prime) (hn : n.Prime) (earlier : r < t) :
    ¬ (primes b ∣ total t - total r) := by
  obtain ⟨h, ord, fac, _⟩ := genuine_geometry lower hp hm hn
  have tb : t ≤ b := by omega
  have prod : mass b=m*n := by rw [official_mass] at hp; exact_mod_cast hp
  rw [official_mass]
  exact MinTriangular.no_triangular_remainder_semiprime (by omega : 2 < b-t)
    ord (by omega) fac prod hm hn earlier

/-- The canonical remainder at a triangular nonprime prefix with semiprime
lower prime mass is never triangular. -/
theorem genuine_nontriangular_remainder {b t m n : ℕ}
    (lower : total t = others b) (hp : primes b = (m : ℤ)*n)
    (hm : m.Prime) (hn : n.Prime) (r : ℕ) :
    total t % primes b ≠ total r := by
  intro eqr
  obtain ⟨_, _, _, hmass⟩ := genuine_geometry lower hp hm hn
  have pos : 0 < primes b := by rw [hp]; exact_mod_cast Nat.mul_pos hm.pos hn.pos
  have smallr : total r < total t := by
    rw [← eqr]
    exact (Int.emod_lt_of_pos _ pos).trans hmass
  have hr : r < t := by
    by_contra! le
    have cmp := Nat.mul_le_mul le (Nat.succ_le_succ le)
    have cmp' : (t : ℤ)*(t+1) ≤ (r : ℤ)*(r+1) := by exact_mod_cast cmp
    linarith only [smallr, twice_total r, twice_total t, cmp']
  apply genuine_least_triangle lower hp hm hn hr
  refine ⟨total t / primes b, ?_⟩
  have eid := Int.emod_add_mul_ediv (total t) (primes b)
  omega

#print axioms genuine_geometry
#print axioms genuine_least_triangle
#print axioms genuine_nontriangular_remainder

end OMA.S_mo_212985.GenuineModulus
