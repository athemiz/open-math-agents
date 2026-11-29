import Mathlib

namespace OMA.S_mo_212985.PrimitiveDeterminant

theorem rescale (g m n k : ℤ) :
    (g*n)*(g*k)-(g*m)^2 = g^2*(n*k-m^2) := by ring

theorem counts_at_least {m n k : ℤ} (hm : 0 ≤ m)
    (gap : 513 ≤ n*k-m^2) (product : 15*(n*k) < 16*m^2)
    (ratio : 55288*m < 10000*n) : 88 ≤ m ∧ 487 ≤ n := by
  have hm' : 88 ≤ m := by
    by_contra! h
    have h' : m ≤ 87 := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ 87+m by omega)]
  exact ⟨hm', by omega⟩

/-- The numerical inequalities used to eliminate all primitive numerators at least 23. -/
theorem large_numerator {δ r logN error : ℝ} (nonneg : 0 ≤ δ) (small : δ ≤ 1)
    (rank : 28 < r^2) (logarithm : 3366/1000 < logN) (tolerance : error < 35/100) :
    δ+1/4+(δ+1/2)^2/r^2-logN/2 < -error := by
  have sq : (δ+1/2)^2 ≤ 9/4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr small) (show 0 ≤ 2+δ by linarith)]
  have size : (δ+1/2)^2/r^2 < 9/112 := by
    apply (div_lt_iff₀ (by linarith : 0 < r^2)).2
    linarith
  linarith

theorem known : (1:ℤ)*1-1^2=0 := by decide

#print axioms rescale
#print axioms counts_at_least
#print axioms large_numerator
#print axioms known

end OMA.S_mo_212985.PrimitiveDeterminant
