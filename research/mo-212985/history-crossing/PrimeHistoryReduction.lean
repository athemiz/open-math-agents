import PrimeHistoryAllLarge
import CertificadoAposQuinto

namespace OMA.S_mo_212985.PrimeHistory

open Progress FourthMeissel

private theorem exists_previous_prime {p : ℕ} (big : 2 < p) :
    ∃ r : ℕ, r.Prime ∧ r < p ∧ ∀ q : ℕ, r < q → q < p → ¬ q.Prime := by
  let s := p.primesBelow
  have nonempty : s.Nonempty := ⟨2, Nat.mem_primesBelow.mpr ⟨big, Nat.prime_two⟩⟩
  let r := s.max' nonempty
  have member : r ∈ s := Finset.max'_mem s nonempty
  have info := Nat.mem_primesBelow.mp member
  refine ⟨r, info.2, info.1, ?_⟩
  intro q after before prime
  have contained : q ∈ s := Nat.mem_primesBelow.mpr ⟨before, prime⟩
  exact (not_le_of_gt after) (Finset.le_max' s q contained)

private theorem small_value {p : ℕ} (small : p ≤ 400000000) :
    (primePrefix p : ℤ) ≤ 83556903507072345 := by
  have size : primes (p : ℤ) ≤ total (400000000 : ℤ) := by
    unfold primes total
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      have interval := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro q member _
      have lo := (Finset.mem_Icc.mp member).1
      omega
  have v := twice_total 400000000
  norm_num at v
  rw [cast_primePrefix]
  omega

/-- An exact remaining condition for uniqueness, using the two actual earlier prime sums. -/
def excludesMatchingHistory : Prop :=
  ∀ (p r y : ℕ), 400000000 ≤ p → p.Prime → r.Prime → r < p →
    (∀ q : ℕ, r < q → q < p → ¬ q.Prime) →
    83556903507072345 < y → primePrefix r < y → y ≤ primePrefix r + p →
    (y : ℤ) ∈ integerSums ∩ nonprimeSums → ¬ matchesPredecessors y p r

theorem original_iff_excludesMatchingHistory :
    integerSums ∩ nonprimeSums ∩ primeSums = {28} ↔ excludesMatchingHistory := by
  constructor
  · intro solved p r y big pPrime rPrime rp gap large lower upper pair history
    have pMem := (mem_from_prior_sums big pPrime rPrime rp gap lower upper).mpr history
    have hit : (y : ℤ) ∈ integerSums ∩ nonprimeSums ∩ primeSums := ⟨pair, pMem⟩
    rw [solved, Set.mem_singleton_iff] at hit
    omega
  · intro exclude
    ext x
    constructor
    · intro hit
      by_cases covered : x ≤ 83556903507072345
      · have earlier : x ∈ (integerSums ∩ nonprimeSums ∩ primeSums) ∩
          Set.Iic (83556903507072345 : ℤ) := ⟨hit, covered⟩
        rwa [LowerFactors.Range.FifthBoundary.singleton_through_fifth] at earlier
      obtain ⟨z, zPrime, eq⟩ := hit.2
      let p := z.toNat
      have prime : p.Prime := zPrime
      have positive := zPrime.pos
      have cast : (p : ℤ) = z := Int.toNat_of_nonneg (by omega)
      change x = primes z at eq
      rw [← cast, ← cast_primePrefix] at eq
      have big : 400000000 ≤ p := by
        by_contra! small
        have size := small_value small.le
        omega
      obtain ⟨r, rPrime, rp, gap⟩ := exists_previous_prime (show 2 < p by omega)
      have step := primePrefix_at_next prime rp gap
      have lower : primePrefix r < primePrefix p := by omega
      rw [eq] at hit
      have no := exclude p r (primePrefix p) big prime rPrime rp gap (by omega) lower (by omega) hit.1
      exact False.elim (no ((mem_iff_two_predecessors big prime rPrime rp gap lower le_rfl).mp hit.2))
    · intro h
      obtain rfl := Set.mem_singleton_iff.mp h
      exact witness

#print axioms original_iff_excludesMatchingHistory

end OMA.S_mo_212985.PrimeHistory
