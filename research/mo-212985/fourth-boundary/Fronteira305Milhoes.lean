import CertificadoCemMilhoes

namespace OMA.S_mo_212985.LowerFactors.Range.FourthBoundary

open Progress

private theorem composite_increment {n : ℕ} (hn : ¬(n+1).Prime) :
    primes ((n+1 : ℕ) : ℤ) = primes (n : ℤ) := by
  rw [TerminalPrimePower.primes_eq_sum_primesLE, TerminalPrimePower.primes_eq_sum_primesLE,
    Nat.primesLE_succ, if_neg hn]

theorem fourth_lower_value (state : State 100000000 304770374 2441520842299055) :
    others (304770375 : ℤ) = 44000970048906445 := by
  have composite : ¬(304770374+1 : ℕ).Prime :=
    Nat.not_prime_mul (a:=5) (b:=60954075) (by decide) (by decide)
  have ps := (composite_increment composite).trans state.known
  change primes (304770375 : ℤ) = 2441520842299055 at ps
  have partitionAt := partition (304770375 : ℤ)
  have triangular := twice_total 304770375
  norm_num at triangular
  linarith

theorem extend_to_fourth (state : State 100000000 304770374 2441520842299055) :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (44000970048906444 : ℤ) = {28} := by
  ext x
  constructor
  · rintro ⟨hit,limit⟩
    change x ≤ 44000970048906444 at limit
    by_cases earlier : x ≤ 4720790338332705
    · have known : x ∈ (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (4720790338332705 : ℤ) :=
        ⟨hit,earlier⟩
      rwa [AfterThird.certified_through_100m] at known
    obtain ⟨⟨⟨t, ht⟩, b, np, hb⟩, _⟩ := hit
    change x = others b at hb
    change total t = x at ht
    have lo : (100000000 : ℤ) < b := by
      by_contra! h
      have lower := nonprimePrefixMonotone h
      rw [AfterThird.endpoint_at_hundred_million AfterThird.checked_through_99999999, ← hb] at lower
      omega
    have hi : b ≤ (304770374 : ℤ) := by
      by_contra! h
      have lower := nonprimePrefixMonotone (show (304770375 : ℤ) ≤ b by omega)
      rw [fourth_lower_value state, ← hb] at lower
      omega
    have tpos : 0 ≤ t := by
      by_contra! neg
      have zero : total t = 0 := by simp [total, Finset.Icc_eq_empty_of_lt (show t < 1 by omega)]
      omega
    have bt : (b.toNat : ℤ) = b := Int.toNat_of_nonneg (by omega)
    have tt : (t.toNat : ℤ) = t := Int.toNat_of_nonneg tpos
    exact False.elim (state.clear b.toNat (by omega) (by omega) np t.toNat (by rw [bt,tt,←hb,ht]))
  · intro h
    obtain rfl := Set.mem_singleton_iff.mp h
    exact ⟨witness,by decide⟩

theorem endpoint_305m (state : State 304770375 304999999 2445116662950713) :
    others (305000000 : ℤ) = 44067383489549287 := by
  have composite : ¬(304999999+1 : ℕ).Prime :=
    Nat.not_prime_mul (a:=2) (b:=152500000) (by decide) (by decide)
  have ps := (composite_increment composite).trans state.known
  change primes (305000000 : ℤ) = 2445116662950713 at ps
  have partitionAt := partition (305000000 : ℤ)
  have triangular := twice_total 305000000
  norm_num at triangular
  linarith

theorem extend_past_fourth
    (before : State 100000000 304770374 2441520842299055)
    (afterRange : State 304770375 304999999 2445116662950713)
    (skip : (44000970048906445 : ℤ) ∉ primeSums) :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (44067383554687502 : ℤ) = {28} := by
  have old := AfterSecond.extend_missed_candidate (start:=304770375) (finish:=304999999)
    (old:=44000970048906444) (top:=44067383489549286) (extend_to_fourth before) (by decide)
    (by decide) (fourth_lower_value before) skip afterRange (endpoint_305m afterRange)
  have mono : Monotone total := by
    intro i j order
    unfold total
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.Icc_subset_Icc_right order
    · intro n hn _
      have := (Finset.mem_Icc.mp hn).1
      omega
  have lower := twice_total 296875001
  have upper := twice_total 296875002
  norm_num at lower upper
  ext x
  constructor
  · rintro ⟨hit, limit⟩
    change x ≤ 44067383554687502 at limit
    by_cases earlier : x ≤ 44067383489549286
    · have known : x ∈ (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (44067383489549286 : ℤ) :=
        ⟨hit,earlier⟩
      rwa [old] at known
    obtain ⟨t, ht⟩ := hit.1.1
    change total t = x at ht
    by_cases small : t ≤ 296875001
    · have := mono small
      omega
    · have := mono (show 296875002 ≤ t by omega)
      omega
  · intro h
    obtain rfl := Set.mem_singleton_iff.mp h
    exact ⟨witness,by decide⟩

#print axioms extend_past_fourth

end OMA.S_mo_212985.LowerFactors.Range.FourthBoundary
