import CertificadoDepoisDoEncontro

namespace OMA.S_mo_212985.LowerFactors.Range.AfterSecond

open Progress

theorem third_start : State 58350828 58350828 98016240145425 := by
  have np := AfterFirst.following.1
  have both := partition (58350828:ℤ)
  have tri := twice_total 58350828
  norm_num at tri
  refine ⟨?_,by omega⟩
  change primes (58350828:ℤ)=98016240145425
  linarith

theorem at_third_lower
    (state : State 58350828 87388599 214844792156995) :
    others (87388600:ℤ)=3603538956517305 ∧ total (84894510:ℤ)=3603538956517305 := by
  have previous := state.known
  have composite : ¬Nat.Prime (87388599+1) :=
    Nat.not_prime_mul (a:=2) (b:=43694300) (by decide) (by decide)
  have same : primes (((87388599:ℕ)+1:ℕ):ℤ)=primes ((87388599:ℕ):ℤ) := by
    rw [TerminalPrimePower.primes_eq_sum_primesLE, TerminalPrimePower.primes_eq_sum_primesLE,
      Nat.primesLE_succ,if_neg composite]
  have lower := same.trans previous
  change primes (87388600:ℤ)=214844792156995 at lower
  have both := partition (87388600:ℤ)
  have tri := twice_total 87388600
  have upperTri := twice_total 84894510
  norm_num at tri upperTri
  constructor <;> linarith

/-- Extend a singleton interval across a missed candidate and a checked range
of nonprime cutoffs. The lower cutoff at the new endpoint may itself be triangular. -/
theorem extend_missed_candidate {start finish ps : ℕ} {old top : ℤ}
    (old_bound : (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic old = {28})
    (positive : 0 ≤ old) (covered : 28 ≤ top)
    (first : others (start:ℤ)=old+1) (skipped : old+1 ∉ primeSums)
    (state : State start finish ps) (endpoint : others ((finish:ℤ)+1)=top+1) :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic top = {28} := by
  ext x
  constructor
  · rintro ⟨hit,limit⟩
    by_cases earlier : x≤old
    · have known : x∈(integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic old := ⟨hit,earlier⟩
      rwa [old_bound] at known
    have after : old+1<x := by
      have ne : x≠old+1 := by rintro rfl; exact skipped hit.2
      omega
    obtain ⟨⟨⟨t, ht⟩,b,np,hb⟩,_⟩ := hit
    change x=others b at hb
    change total t=x at ht
    change x≤top at limit
    have low : (start:ℤ)<b := by
      by_contra! wrong
      have bound := nonprimePrefixMonotone wrong
      rw [first, ← hb] at bound
      omega
    have high : b≤(finish:ℤ) := by
      by_contra! wrong
      have bound := nonprimePrefixMonotone (show (finish:ℤ)+1≤b by omega)
      rw [endpoint, ← hb] at bound
      omega
    have tpos : 0≤t := by
      by_contra! neg
      have e : total t=0 := by simp [total, Finset.Icc_eq_empty_of_lt (show t<1 by omega)]
      omega
    have bcast : (b.toNat:ℤ)=b := Int.toNat_of_nonneg (by omega)
    have tcast : (t.toNat:ℤ)=t := Int.toNat_of_nonneg tpos
    exact False.elim (state.clear b.toNat (by omega) (by omega) np t.toNat
      (by rw [bcast,tcast,←hb,ht]))
  · intro one
    obtain rfl := Set.mem_singleton_iff.mp one
    exact ⟨witness,covered⟩

#print axioms third_start
#print axioms at_third_lower
#print axioms extend_missed_candidate

end OMA.S_mo_212985.LowerFactors.Range.AfterSecond
