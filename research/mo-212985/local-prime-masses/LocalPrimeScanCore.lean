import PrefixosPorLacunas
import QuadradosPorRestos

namespace OMA.S_mo_212985.LocalPrimeMasses

open Progress BitSieve

/-- Prefix values below the local left endpoint are irrelevant to this scan. -/
def windowOK (lower sum : ℕ) : Bool := decide (sum < lower) || allowedByResidues sum

private theorem prime_prefix_mono {a b : ℕ} (order : a ≤ b) :
    primes (a : ℤ) ≤ primes (b : ℤ) := by
  rw [TerminalPrimePower.primes_eq_sum_primesLE, TerminalPrimePower.primes_eq_sum_primesLE]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p member
    obtain ⟨below, hp⟩ := Nat.mem_primesLE.mp member
    exact Nat.mem_primesLE.mpr ⟨below.trans order, hp⟩
  · intro p _ _
    positivity

theorem window_seed {base lower : ℕ}
    (anchor : primes (base : ℤ) = (lower : ℤ))
    (startOK : allowedByResidues lower = true) : Checked (windowOK lower) base lower := by
  refine ⟨anchor.symm, ?_⟩
  intro n above
  have weight := prime_prefix_mono above
  rw [anchor] at weight
  have below : (primes (n : ℤ)).toNat ≤ lower := by omega
  rcases lt_or_eq_of_le below with strict | equal
  · simp [windowOK, strict]
  · simp [windowOK, equal, startOK]

theorem no_triangular_prime_prefix_in_window {last lower upper : ℕ}
    (checked : Checked (windowOK lower) last upper)
    (large : 54047322253 < lower) :
    (integerSums ∩ primeSums) ∩ Set.Icc (lower : ℤ) (upper : ℤ) = ∅ := by
  ext x
  constructor
  · rintro ⟨⟨⟨t, ht⟩, ⟨p, hp, hpSum⟩⟩, ⟨xLower, xUpper⟩⟩
    change total t = x at ht
    change x = primes p at hpSum
    have xPositive : 0 < x := by omega
    have pPositive : 0 ≤ p := by
      have := hp.two_le
      omega
    have pValue : primes (p.toNat : ℤ) = x := by
      simpa only [Int.toNat_of_nonneg pPositive] using hpSum.symm
    have pass : windowOK lower x.toNat = true := by
      by_cases inside : p.toNat ≤ last
      · simpa only [pValue] using checked.2 p.toNat inside
      · have monotone := prime_prefix_mono (show last ≤ p.toNat by omega)
        have atEnd : primes (last : ℤ) = x := by
          have endpoint := checked.1
          omega
        simpa only [atEnd] using checked.2 last le_rfl
    have lowerBound : ¬ x.toNat < lower := by omega
    have accepted : allowed x.toNat = true := by
      simpa [windowOK, lowerBound, allowedByResidues_eq] using pass
    have tPositive : 0 ≤ t := by
      by_contra! negative
      have value : total t = 0 := by
        simp [total, Finset.Icc_eq_empty_of_lt (show t < 1 by omega)]
      omega
    have triangle : total (t.toNat : ℤ) = x := by
      simpa only [Int.toNat_of_nonneg tPositive] using ht
    have square : (2 * t.toNat + 1) ^ 2 = x.toNat * 8 + 1 := by
      have intSquare : (2 * (t.toNat : ℤ) + 1) ^ 2 = (x.toNat : ℤ) * 8 + 1 := by
        rw [Int.toNat_of_nonneg xPositive.le]
        nlinarith only [twice_total t.toNat, triangle]
      exact_mod_cast intSquare
    simp only [allowed, decide_eq_true_eq] at accepted
    rcases accepted with small | exception | notSquare
    · omega
    · omega
    · rw [← square, Nat.sqrt_eq'] at notSquare
      exact (notSquare rfl).elim
  · simp

#print axioms window_seed
#print axioms no_triangular_prime_prefix_in_window

end OMA.S_mo_212985.LocalPrimeMasses
