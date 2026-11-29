import Legendre244ThirdBracket
import CertificadoAteTerceiroEncontro

namespace OMA.S_mo_212985.LowerFactors.Range.AfterThird

open Progress BitSieve.Certified

theorem through_jump {x : ℤ} (low : 3603538956517304 < x)
    (high : x ≤ 3603539176047850) : x ∉ primeSums := by
  apply AfterFirst.strict_prime_gap (n := 372208230)
  · rw [aggregate_third_bracket.1]; omega
  · change x < primes 372208231
    rw [aggregate_third_bracket.2]; omega

theorem third_skipped : (3603538956517305 : ℤ) ∉ primeSums :=
  through_jump (by decide) (by decide)

theorem third_lower_pair :
    others (87388600 : ℤ) = 3603538956517305 ∧
    total (84894510 : ℤ) = 3603538956517305 ∧
    (3603538956517305 : ℤ) ∉ primeSums :=
  ⟨AfterSecond.third_lower.1, AfterSecond.third_lower.2, third_skipped⟩

theorem certified_through_prime_jump :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (3603539176047850 : ℤ) = {28} := by
  ext x
  constructor
  · rintro ⟨hit, cap⟩
    change x ≤ 3603539176047850 at cap
    by_cases low : x ≤ 3603538956517304
    · have prior : x ∈ (integerSums ∩ nonprimeSums ∩ primeSums) ∩
          Set.Iic (3603538956517304 : ℤ) := ⟨hit, low⟩
      rwa [AfterSecond.certified_to_third_lower] at prior
    · exact False.elim (through_jump (by omega) cap hit.2)
  · intro hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨witness, by decide⟩

#print axioms through_jump
#print axioms third_skipped
#print axioms third_lower_pair
#print axioms certified_through_prime_jump

end OMA.S_mo_212985.LowerFactors.Range.AfterThird
