import FalsoSobreviventeLacuna
import SeparacaoDosPrefixosTraduzidos

namespace OMA.S_mo_212985.TerminalGap

open Progress TranslatedPrefixes TwoSquareTest

theorem translation_anchor :
    total (4924146 : ℤ) = 12123609376731 ∧
    total (5386790 : ℤ) = 14508755945445 := by
  have lower := twice_total 4924146
  have upper := twice_total 5386790
  change 2*total (4924146 : ℤ) = (4924146 : ℤ)*(4924146+1) at lower
  change 2*total (5386790 : ℤ) = (5386790 : ℤ)*(5386790+1) at upper
  norm_num at lower upper
  exact ⟨by omega, by omega⟩

/-- The genuine prime prefix and its canonical lower prime sum admit one
simultaneous triangular translation by the terminal prime. -/
theorem unique_translation_at_false_prime (a c : ℕ) (k : ℤ) :
    (total (a : ℤ) = primes 34059983 + k*34059983 ∧
      total (c : ℤ) = primes 34059983 +
        primes (endpoint (primes 34059983) : ℤ) + k*34059983) ↔
    a = 4924146 ∧ c = 5386790 ∧ k = -655998 := by
  rw [lower_cutoff]
  change (total (a : ℤ) = primes 34059983+k*34059983 ∧
    total (c : ℤ) = primes 34059983+primes (8585108 : ℤ)+k*34059983) ↔ _
  rw [terminal_sum,lower_sum]
  constructor
  · rintro ⟨ha,hc⟩
    have lower : total (a : ℤ) = 12123609376731+(k+655998)*34059983 := by
      linarith only [ha]
    have upper : total (c : ℤ) = 12123609376731+2385146568714+(k+655998)*34059983 := by
      linarith only [hc]
    have base : total (5386790 : ℤ) = 12123609376731+2385146568714 := by
      rw [translation_anchor.2]
      decide
    obtain ⟨a_eq,c_eq,k_eq⟩ :=
      translated_prefixes_unique (p := 34059983) (t := 4924146) (B := 5386790)
        (k := k+655998) terminal_prime (by decide) (by decide)
        translation_anchor.1 base lower upper
    exact ⟨a_eq,c_eq,by omega⟩
  · rintro ⟨rfl,rfl,rfl⟩
    change total (4924146 : ℤ) = 34466890104765 + (-655998)*34059983 ∧
      total (5386790 : ℤ) = 34466890104765 + 2385146568714 + (-655998)*34059983
    rw [translation_anchor.1,translation_anchor.2]
    decide

#print axioms translation_anchor
#print axioms unique_translation_at_false_prime

end OMA.S_mo_212985.TerminalGap
