import CertificadoAposQuinto
import LocalPrimeWindows
import PadTriangularWindows

namespace OMA.S_mo_212985.PrimePrefixWindows

open Progress LocalPrimeMasses LowerFactors.Range

private theorem pad_closed {lo hi a b paddedLo paddedHi : ℤ}
    (absent : (integerSums ∩ primeSums) ∩ Set.Icc lo hi = ∅)
    (left : lo ≤ total (a + 1)) (right : total b ≤ hi)
    (before : total a < paddedLo) (after : paddedHi < total (b + 1)) :
    (integerSums ∩ primeSums) ∩ Set.Icc paddedLo paddedHi = ∅ := by
  have padded := pad_window absent left right
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨pair, lower, upper⟩
  have bad : x ∈ (integerSums ∩ primeSums) ∩ Set.Ioo (total a) (total (b + 1)) :=
    ⟨pair, by omega, by omega⟩
  rw [padded] at bad
  exact bad

theorem fifth_padded :
    (integerSums ∩ primeSums) ∩ Set.Icc (83545515668493452 : ℤ) 83568312562891379 = ∅ := by
  have a := twice_total 408767698
  have a' := twice_total 408767699
  have b := twice_total 408823463
  have b' := twice_total 408823464
  norm_num at a a' b b'
  apply pad_closed (a := 408767698) (b := 408823463) fifth_no_triangular_prime_prefixes
  all_goals (norm_num; omega)

theorem singleton_through_fifth_prime_window :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (83568312562891379 : ℤ) = {28} := by
  exact extend_singleton FifthBoundary.singleton_through_fifth (by decide) (by decide) fifth_padded

theorem sixth_padded :
    (integerSums ∩ primeSums) ∩ Set.Icc (208937170806672037 : ℤ) 208973311797279654 = ∅ := by
  have a := twice_total 646432008
  have a' := twice_total 646432009
  have b := twice_total 646487913
  have b' := twice_total 646487914
  norm_num at a a' b b'
  apply pad_closed (a := 646432008) (b := 646487913) sixth_no_triangular_prime_prefixes
  all_goals (norm_num; omega)

#print axioms fifth_padded
#print axioms singleton_through_fifth_prime_window
#print axioms sixth_padded

end OMA.S_mo_212985.PrimePrefixWindows
