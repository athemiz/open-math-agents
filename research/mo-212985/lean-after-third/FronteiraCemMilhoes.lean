import CertificadoAteTerceiroEncontro

namespace OMA.S_mo_212985.LowerFactors.Range.AfterThird

open Progress

theorem start_at_third : State 87388600 87388600 214844792156995 := by
  have lower := AfterSecond.third_lower.1
  have both := partition (87388600:ℤ)
  have tri := twice_total 87388600
  norm_num at tri
  refine ⟨?_, by omega⟩
  change primes (87388600:ℤ) = 214844792156995
  linarith

theorem endpoint_at_hundred_million (state : State 87388600 99999999 279209790387276) :
    others (100000000:ℤ) = 4720790259612724 := by
  have np : ¬(99999999+1:ℕ).Prime :=
    Nat.not_prime_mul (a:=2) (b:=50000000) (by decide) (by decide)
  have same : primes (((99999999:ℕ)+1:ℕ):ℤ) = primes ((99999999:ℕ):ℤ) := by
    rw [TerminalPrimePower.primes_eq_sum_primesLE, TerminalPrimePower.primes_eq_sum_primesLE,
      Nat.primesLE_succ, if_neg np]
  have ps := same.trans state.known
  change primes (100000000:ℤ) = 279209790387276 at ps
  have both := partition (100000000:ℤ)
  have tri := twice_total 100000000
  norm_num at tri
  linarith

theorem reach_next_triangular
    (state : State 87388600 99999999 279209790387276)
    (skip : (3603538956517305:ℤ) ∉ primeSums) :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (4720790338332705:ℤ) = {28} := by
  have old := AfterSecond.extend_missed_candidate (start:=87388600) (finish:=99999999)
    (top:=4720790259612723) AfterSecond.certified_to_third_lower (by decide) (by decide)
    AfterSecond.third_lower.1 skip state (endpoint_at_hundred_million state)
  have mono : Monotone total := by
    intro i j order
    unfold total
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.Icc_subset_Icc_right order
    · intro n hn _
      have := (Finset.mem_Icc.mp hn).1
      omega
  have lo := twice_total 97167795
  have hi := twice_total 97167796
  norm_num at lo hi
  ext x
  constructor
  · rintro ⟨hit, bound⟩
    change x ≤ 4720790338332705 at bound
    by_cases prior : x ≤ 4720790259612723
    · have known : x ∈ (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (4720790259612723:ℤ) :=
        ⟨hit, prior⟩
      rwa [old] at known
    · obtain ⟨t, eq⟩ := hit.1.1
      change total t = x at eq
      by_cases small : t ≤ 97167795
      · have := mono small
        omega
      · have := mono (show 97167796 ≤ t by omega)
        omega
  · intro hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨witness, by decide⟩

#print axioms reach_next_triangular

end OMA.S_mo_212985.LowerFactors.Range.AfterThird
