import SixthLowerRangeCertificate

namespace OMA.S_mo_212985.LowerFactors.Range.BeforeSixth

open Progress

example : others (419791181 : ℤ) = total (408795555 : ℤ) := fifth_lower_at_start

example : primes (663430729 : ℤ) = 11114822740984434 := checked_before_sixth.known

example {b t : ℕ} (lo : 419791181 < b) (hi : b ≤ 663430729)
    (nonprime : ¬ b.Prime) : others (b : ℤ) ≠ total (t : ℤ) :=
  clear_before_sixth lo hi nonprime

#print axioms fifth_lower_at_start
#print axioms checked_before_sixth
#print axioms clear_before_sixth

end OMA.S_mo_212985.LowerFactors.Range.BeforeSixth
