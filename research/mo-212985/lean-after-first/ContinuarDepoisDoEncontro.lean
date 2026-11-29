import CertificadoInferiorQuarentaMilhoes

namespace OMA.S_mo_212985.LowerFactors.Range.AfterFirst

open Progress

/-- Every integer strictly between the sums at adjacent integer cutoffs
is skipped by the sequence of prime prefixes. -/
theorem strict_prime_gap {n x : ℤ} (below : primes n<x) (above : x<primes (n+1)) :
    x ∉ primeSums := by
  have mono : Monotone primes := by
    intro a b h
    unfold primes
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro z hz
      obtain ⟨bound,keep⟩ := Finset.mem_filter.mp hz
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp bound
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo,hi.trans h⟩,keep⟩
    · intro z hz _
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1
      omega
  rintro ⟨q,_,h⟩
  change x=primes q at h
  rcases le_or_gt q n with left | right
  · have := mono left
    omega
  · have := mono (show n+1≤q by omega)
    omega

theorem first_skipped
    (bracket : primes (173297086:ℤ)=813577554245256 ∧ primes (173297087:ℤ)=813577727542343) :
    (813577626225078:ℤ) ∉ primeSums := by
  apply strict_prime_gap (n:=173297086)
  · rw [bracket.1]; decide
  · change (813577626225078:ℤ)<primes 173297087
    rw [bracket.2]; decide

theorem startState : State 41577291 41577291 50757958012908 := by
  have np := Range.next_endpoint.1
  have both := partition (41577291:ℤ)
  have tri := twice_total 41577291
  norm_num at tri
  refine ⟨?_,by omega⟩
  change primes (41577291:ℤ)=50757958012908
  linarith

theorem next_lower
    (state : State 41577291 58350827 98016240145425) :
    others (58350828:ℤ)=1604393353172781 ∧ total (56646153:ℤ)=1604393353172781 := by
  have previous := state.known
  have composite : ¬Nat.Prime (58350827+1) :=
    Nat.not_prime_mul (a:=2) (b:=29175414) (by decide) (by decide)
  have same : primes (((58350827:ℕ)+1:ℕ):ℤ)=primes ((58350827:ℕ):ℤ) := by
    rw [TerminalPrimePower.primes_eq_sum_primesLE, TerminalPrimePower.primes_eq_sum_primesLE,
      Nat.primesLE_succ,if_neg composite]
  have lower := same.trans previous
  change primes (58350828:ℤ)=98016240145425 at lower
  have both := partition (58350828:ℤ)
  have tri := twice_total 58350828
  have upperTri := twice_total 56646153
  norm_num at tri upperTri
  constructor <;> linarith

theorem extend_past_first (skipped : (813577626225078:ℤ) ∉ primeSums)
    (state : State 41577291 58350827 98016240145425) :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (1604393353172780:ℤ) = {28} := by
  ext x
  constructor
  · rintro ⟨hit,limit⟩
    by_cases old : x≤813577626225077
    · have known : x∈(integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (813577626225077:ℤ) := ⟨hit,old⟩
      rwa [Range.certified_interval] at known
    have after : 813577626225078<x := by
      have ne : x≠813577626225078 := by rintro rfl; exact skipped hit.2
      omega
    obtain ⟨⟨⟨t, ht⟩,b,np,hb⟩,_⟩ := hit
    change x=others b at hb
    change total t=x at ht
    change x≤1604393353172780 at limit
    have low : (41577291:ℤ)<b := by
      by_contra! wrong
      have bound := nonprimePrefixMonotone wrong
      rw [Range.next_endpoint.1, ← hb] at bound
      omega
    have high : b≤58350827 := by
      by_contra! wrong
      have bound := nonprimePrefixMonotone (show (58350828:ℤ)≤b by omega)
      rw [(next_lower state).1, ← hb] at bound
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
    exact ⟨witness,by decide⟩

#print axioms first_skipped
#print axioms startState
#print axioms next_lower
#print axioms extend_past_first

end OMA.S_mo_212985.LowerFactors.Range.AfterFirst
