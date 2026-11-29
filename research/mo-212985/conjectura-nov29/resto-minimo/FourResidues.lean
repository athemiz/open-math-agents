import BaseDaProva
import Mathlib.Data.Int.ModEq

namespace OMA.S_mo_212985.FourResidues

open Progress

private theorem prime_product_roots {p : ℕ} (hp : p.Prime) (r t : ℤ) :
    (p : ℤ) ∣ (r - t) * (r + t + 1) ↔
      (r ≡ t [ZMOD (p : ℤ)]) ∨ (r ≡ -t - 1 [ZMOD (p : ℤ)]) := by
  rw [(Nat.prime_iff_prime_int.mp hp).dvd_mul]
  simp only [Int.modEq_iff_dvd, show t - r = -(r - t) by ring,
    show -t - 1 - r = -(r + t + 1) by ring, Int.dvd_neg]

/-- The four CRT combinations for the two linear factors of a difference of
doubled triangular values. Repeated classes are possible in the statement. -/
theorem four_residues_product {p q : ℕ} {r t b : ℤ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hbp : b ≡ t [ZMOD (p : ℤ)]) (hbq : b ≡ -t - 1 [ZMOD (q : ℤ)]) :
    ((p : ℤ) * q ∣ (r - t) * (r + t + 1)) ↔
      (r ≡ t [ZMOD (p : ℤ) * q]) ∨ (r ≡ b [ZMOD (p : ℤ) * q]) ∨
      (r ≡ -t - 1 [ZMOD (p : ℤ) * q]) ∨ (r ≡ -b - 1 [ZMOD (p : ℤ) * q]) := by
  have coprime := (Nat.coprime_primes hp hq).mpr hpq
  have crt {x y : ℤ} : ((x ≡ y [ZMOD (p : ℤ)]) ∧ (x ≡ y [ZMOD (q : ℤ)])) ↔
      (x ≡ y [ZMOD (p : ℤ) * q]) :=
    Int.modEq_and_modEq_iff_modEq_mul (by simpa using coprime)
  have dvd_crt {x : ℤ} : ((p : ℤ) * q ∣ x) ↔ ((p : ℤ) ∣ x) ∧ ((q : ℤ) ∣ x) := by
    simpa only [Int.modEq_iff_dvd, sub_zero] using (crt (x := 0) (y := x)).symm
  have hbp' : -b - 1 ≡ -t - 1 [ZMOD (p : ℤ)] := hbp.neg.sub_right 1
  have hbq' : -b - 1 ≡ t [ZMOD (q : ℤ)] := by
    have reflected := hbq.neg.sub_right 1
    rw [show -(-t - 1) - 1 = t by ring] at reflected
    exact reflected
  rw [dvd_crt, prime_product_roots hp, prime_product_roots hq]
  constructor
  · rintro ⟨hrp | hrp, hrq | hrq⟩
    · exact Or.inl (crt.mp ⟨hrp, hrq⟩)
    · exact Or.inr (Or.inl (crt.mp ⟨hrp.trans hbp.symm, hrq.trans hbq.symm⟩))
    · exact Or.inr (Or.inr (Or.inr (crt.mp ⟨hrp.trans hbp'.symm, hrq.trans hbq'.symm⟩)))
    · exact Or.inr (Or.inr (Or.inl (crt.mp ⟨hrp, hrq⟩)))
  · rintro (ht | hb | ht' | hb')
    · obtain ⟨hrp, hrq⟩ := crt.mpr ht
      exact ⟨Or.inl hrp, Or.inl hrq⟩
    · obtain ⟨hrp, hrq⟩ := crt.mpr hb
      exact ⟨Or.inl (hrp.trans hbp), Or.inr (hrq.trans hbq)⟩
    · obtain ⟨hrp, hrq⟩ := crt.mpr ht'
      exact ⟨Or.inr hrp, Or.inr hrq⟩
    · obtain ⟨hrp, hrq⟩ := crt.mpr hb'
      exact ⟨Or.inr (hrp.trans hbp'), Or.inl (hrq.trans hbq')⟩

/-- Classification for the triangular prefixes from `BaseDaProva`.
Oddness permits cancellation of two from the doubled difference. -/
theorem four_triangular_residues {p q r t : ℕ} {b : ℤ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hp₂ : p ≠ 2) (hq₂ : q ≠ 2)
    (hbp : b ≡ (t : ℤ) [ZMOD (p : ℤ)]) (hbq : b ≡ -(t : ℤ) - 1 [ZMOD (q : ℤ)]) :
    (total r ≡ total t [ZMOD (p : ℤ) * q]) ↔
      ((r : ℤ) ≡ (t : ℤ) [ZMOD (p : ℤ) * q]) ∨
      ((r : ℤ) ≡ b [ZMOD (p : ℤ) * q]) ∨
      ((r : ℤ) ≡ -(t : ℤ) - 1 [ZMOD (p : ℤ) * q]) ∨
      ((r : ℤ) ≡ -b - 1 [ZMOD (p : ℤ) * q]) := by
  rw [← four_residues_product hp hq hpq hbp hbq, Int.modEq_iff_dvd]
  have hfactor : ((r : ℤ) - t) * ((r : ℤ) + t + 1) =
      2 * (total r - total t) := by nlinarith only [twice_total r, twice_total t]
  rw [hfactor, ← Int.dvd_neg, neg_sub]
  have hodd : Odd (p * q) := (hp.odd_of_ne_two hp₂).mul (hq.odd_of_ne_two hq₂)
  have hgcd : Int.gcd ((p : ℤ) * q) 2 = 1 := by
    simpa only [Int.gcd_def, Int.natAbs_mul, Int.natAbs_natCast,
      show (2 : ℤ).natAbs = 2 by decide] using
      (Nat.coprime_two_right.mpr hodd).gcd_eq_one
  exact ⟨fun h => dvd_mul_of_dvd_right h 2, fun h => Int.dvd_of_dvd_mul_right_of_gcd_one h hgcd⟩

/-- For the genuine gap factors, divisibility by `b-t` and `b+t+1` supplies
the two CRT conditions directly. -/
theorem four_triangular_residues_of_gap {p q r t : ℕ} {b : ℤ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hp₂ : p ≠ 2) (hq₂ : q ≠ 2)
    (hleft : (p : ℤ) ∣ b - t) (hright : (q : ℤ) ∣ b + t + 1) :
    (total r ≡ total t [ZMOD (p : ℤ) * q]) ↔
      ((r : ℤ) ≡ (t : ℤ) [ZMOD (p : ℤ) * q]) ∨
      ((r : ℤ) ≡ b [ZMOD (p : ℤ) * q]) ∨
      ((r : ℤ) ≡ -(t : ℤ) - 1 [ZMOD (p : ℤ) * q]) ∨
      ((r : ℤ) ≡ -b - 1 [ZMOD (p : ℤ) * q]) := by
  apply four_triangular_residues hp hq hpq hp₂ hq₂
  · exact (Int.modEq_of_dvd hleft).symm
  · apply (Int.modEq_iff_dvd.mpr _).symm
    rw [show b - (-(t : ℤ) - 1) = b + t + 1 by ring]
    exact hright

#print axioms four_residues_product
#print axioms four_triangular_residues
#print axioms four_triangular_residues_of_gap

end OMA.S_mo_212985.FourResidues
