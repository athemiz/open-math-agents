import BaseDaProva

namespace OMA.S_mo_212985.SinglePrimeJump

open Progress

/-- At a triangular nonprime prefix the two endpoint factors give twice the prime sum. -/
private theorem factors {b t : ℕ} (le : t ≤ b) (hit : total t = others b) :
    ((b-t : ℕ) : ℤ) * (b+t+1 : ℤ) = 2 * primes b := by
  rw [Nat.cast_sub le]
  nlinarith only [partition b, twice_total b, twice_total t, hit]

/-- If exactly one prime q is added, every common divisor of the small
endpoint factors divides two. The first endpoint is strictly below q. -/
theorem small_factors_gcd {b t b' t' q : ℕ}
    (left : t < b) (right : t' ≤ b') (before : b < q) (prime : q.Prime)
    (hit : total t = others b) (hit' : total t' = others b')
    (jump : primes b' = primes b + q) :
    (b-t).gcd (b'-t') ∣ 2 := by
  let g := (b-t).gcd (b'-t')
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have gd : g ∣ b-t := Nat.gcd_dvd_left _ _
  have ge : g ∣ b'-t' := Nat.gcd_dvd_right _ _
  have lt : g < q := lt_of_le_of_lt (Nat.le_of_dvd (by omega) gd) (by omega)
  have cop : g.Coprime q := (prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hg lt)).symm
  have di : (g : ℤ) ∣ ((b-t : ℕ) : ℤ) := by exact_mod_cast gd
  have ei : (g : ℤ) ∣ ((b'-t' : ℕ) : ℤ) := by exact_mod_cast ge
  have low := dvd_mul_of_dvd_left di (b+t+1 : ℤ)
  have high := dvd_mul_of_dvd_left ei (b'+t'+1 : ℤ)
  rw [factors left.le hit] at low
  rw [factors right hit', jump] at high
  have diff := dvd_sub high low
  rw [show 2*(primes b+(q:ℤ))-2*primes b=2*q by ring] at diff
  have gdq : g ∣ 2*q := by exact_mod_cast diff
  exact cop.dvd_of_dvd_mul_right gdq

/-- A single new prime cannot preserve a common endpoint difference larger than one. -/
theorem offset_changes {b t b' t' q : ℕ} (left : 1 < b-t) (right : t' ≤ b')
    (before : b < q) (prime : q.Prime)
    (hit : total t = others b) (hit' : total t' = others b')
    (jump : primes b' = primes b + q) : b'-t' ≠ b-t := by
  intro same
  have order : t ≤ b := by omega
  have h0 := factors order hit
  have h1 := factors right hit'
  rw [same, jump] at h1
  have offset : (b':ℤ)-t' = (b:ℤ)-t := by omega
  have eq : ((b-t : ℕ):ℤ) * ((t':ℤ)-t) = q := by
    have sum : (b':ℤ)+t'+1 = ((b:ℤ)+t+1)+2*((t':ℤ)-t) := by omega
    rw [sum, mul_add, h0] at h1
    nlinarith only [h1]
  have dvdZ : ((b-t : ℕ):ℤ) ∣ (q:ℤ) := ⟨(t':ℤ)-t, eq.symm⟩
  have dvdN : b-t ∣ q := by exact_mod_cast dvdZ
  rcases (Nat.dvd_prime prime).mp dvdN with one | all <;> omega

end OMA.S_mo_212985.SinglePrimeJump

#print axioms OMA.S_mo_212985.SinglePrimeJump.small_factors_gcd
#print axioms OMA.S_mo_212985.SinglePrimeJump.offset_changes
