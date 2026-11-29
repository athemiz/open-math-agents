import BaseDaProva

namespace OMA.S_mo_212985.TransportedResidues

open Progress

/-- The observed shifted residue at a neighboring prime prefix differs
from its required residue by exactly the central error. -/
theorem lower_index_transport {b p q y step d : ℤ}
    (lower : others b = y) (interval : primes q - primes p = step)
    (factor : d ∣ total b) :
    d ∣ primes q + primes b - step ↔ d ∣ primes p - y := by
  have recombine : primes q + primes b - step = (primes p - y) + total b := by
    linarith only [partition b, lower, interval]
  rw [recombine]
  constructor
  · intro observed
    have difference := dvd_sub observed factor
    have cancel : (primes p - y + total b) - total b = primes p - y := by ring
    rw [cancel] at difference
    exact difference
  · intro center
    exact dvd_add center factor

/-- A genuine residue-zero label at the neighbor excludes the center
when the local prime sum has nonzero residue. -/
theorem lower_index_witness {b p q y step d : ℤ}
    (lower : others b = y) (interval : primes q - primes p = step)
    (factor : d ∣ total b) (label : d ∣ primes q + primes b) (moves : ¬ d ∣ step) :
    primes p ≠ y := by
  intro hit
  have zero : d ∣ primes p - y := by rw [hit, sub_self]; exact dvd_zero d
  have predicted := (lower_index_transport lower interval factor).2 zero
  have difference := dvd_sub label predicted
  have cancel : primes q + primes b - (primes q + primes b - step) = step := by ring
  rw [cancel] at difference
  exact moves difference

#print axioms lower_index_transport
#print axioms lower_index_witness

end OMA.S_mo_212985.TransportedResidues
