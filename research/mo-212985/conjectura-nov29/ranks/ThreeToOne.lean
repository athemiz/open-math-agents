import ChebyshevRanks
import AuditBeyondSixthRounded

namespace OMA.S_mo_212985.ChebyshevRanks

open EqualRanks
open scoped BigOperators

def boundedRankValues (r : ℕ) : Set ℤ :=
  {y | ∃ p b : ℤ, p.toNat.Prime ∧ ¬ b.toNat.Prime ∧
    (nonprimeTerms b).card ≤ r*(primeTerms p).card ∧
    y = (∑ z ∈ primeTerms p, z) ∧ y = (∑ z ∈ nonprimeTerms b, z)}

def maxNonprimeRank (r : ℕ) : ℕ := r*((2*4^(r^2+2)+1)*(r^2+1+r))

def maxCommonValue (r : ℕ) : ℤ := (maxNonprimeRank r : ℤ)*((maxNonprimeRank r : ℤ)+1)

/-- Every common prefix with a given rank-ratio bound has an explicit mass bound. -/
theorem bounded_rank_mass {r : ℕ} {y : ℤ} (h : y ∈ boundedRankValues r) :
    y ≤ maxCommonValue r := by
  obtain ⟨p,b,hp,hb,hji,hpSum,hbSum⟩ := h
  obtain ⟨i,hi,hci,hs⟩ := primeTerms_rank p hp
  by_cases hbpos : 0 < b
  · obtain ⟨j,_,hcj,hs'⟩ := nonprimeTerms_rank b hb hbpos
    rw [hci,hcj] at hji
    have he : primeRankSum i = nonprimeRankSum j := by
      rw [← hs,← hs',← hpSum,← hbSum]
    have bound := rank_bound hi hji he
    have hJ := hji.trans (Nat.mul_le_mul_left r bound)
    rw [hbSum,hs']
    refine (nonprime_sum_simple j).trans ?_
    have hj : (j:ℤ) ≤ (maxNonprimeRank r:ℤ) := by exact_mod_cast hJ
    unfold maxCommonValue
    exact mul_le_mul hj (by omega) (by positivity) (by positivity)
  · have empty : nonprimeTerms b=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      have hz' := Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1
      omega
    rw [empty,Finset.sum_empty] at hbSum
    rw [hbSum]
    unfold maxCommonValue
    positivity

/-- The three official sums meet only at 28 when j ≤ 3i, at all heights. -/
theorem official_three_to_one : integerSums ∩ boundedRankValues 3 = {28} := by
  ext y
  constructor
  · rintro ⟨ht,hb⟩
    have limit := bounded_rank_mass hb
    norm_num [maxCommonValue,maxNonprimeRank] at limit
    obtain ⟨p,b,hp,hnb,_,hs,hs'⟩ := hb
    have mem : y ∈ (integerSums ∩ nonprimeSums ∩ primeSums) ∩
        Set.Iic (210306232365867099:ℤ) :=
      ⟨⟨⟨ht,⟨b,hnb,hs'⟩⟩,⟨p,hp,hs⟩⟩,by change y ≤ _; omega⟩
    rwa [LowerFactors.Range.AfterSixthExtension.certified_rounded_bound] at mem
  · rintro (rfl : y=28)
    exact ⟨Progress.witness.1.1,11,9,by decide,by decide,by decide,by decide,by decide⟩

#print axioms bounded_rank_mass
#print axioms official_three_to_one

end OMA.S_mo_212985.ChebyshevRanks
