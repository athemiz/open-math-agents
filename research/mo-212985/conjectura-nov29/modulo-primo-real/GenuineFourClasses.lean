import CertifiedRemainders
import FourResidues

namespace OMA.S_mo_212985.GenuineModulus

open Progress

private theorem split_gap {h J U m n : ℕ} (hodd : h % 2 ≠ J % 2)
    (hh : 4 < h) (hJ : 3*h < J) (prod : 2*U = h*J)
    (semi : U=m*n) (hm : m.Prime) (hn : n.Prime) :
    ∃ p q : ℕ, 2 < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧
      U = p*q ∧ p ∣ h ∧ q ∣ J := by
  have finish (a c : ℕ) (ha : 2<a) (hc : a<c) (eq : U=a*c)
      (da : a ∣ h) (dc : c ∣ J) :
      ∃ p q : ℕ, 2 < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧
        U = p*q ∧ p ∣ h ∧ q ∣ J := by
    have ac : a*c=m*n := eq.symm.trans semi
    have ca : c*a=m*n := by rwa [mul_comm c a]
    exact ⟨a,c,ha,hc,
      MinTriangular.prime_of_nontrivial_semiprime_factor (by omega) (by omega) hm hn ca,
      MinTriangular.prime_of_nontrivial_semiprime_factor (by omega) (by omega) hm hn ac,
      eq,da,dc⟩
  by_cases even : h % 2=0
  · have dbl : h=2*(h/2) := by omega
    apply finish (h/2) J (by omega) (by omega) _ _ (dvd_refl _)
    · apply mul_left_cancel₀ (by decide : (2 : ℕ) ≠ 0)
      rw [← mul_assoc, ← dbl, prod]
    · exact ⟨2,by omega⟩
  · have dbl : J=2*(J/2) := by omega
    apply finish h (J/2) (by omega) (by omega) _ (dvd_refl _) _
    · apply mul_left_cancel₀ (by decide : (2 : ℕ) ≠ 0)
      calc
        2*U = h*J := prod
        _ = h*(2*(J/2)) := congrArg (h*·) dbl
        _ = 2*(h*(J/2)) := by ring
    · exact ⟨2,by omega⟩

/-- All four index classes, with the genuine prime prefix as modulus and the
actual lower endpoint and triangular index as representatives. -/
theorem genuine_four_classes {b t m n : ℕ} (lower : total t = others b)
    (hp : primes b = (m : ℤ)*n) (hm : m.Prime) (hn : n.Prime) (r : ℕ) :
    (total r ≡ total t [ZMOD primes b]) ↔
      ((r : ℤ) ≡ (t : ℤ) [ZMOD primes b]) ∨
      ((r : ℤ) ≡ (b : ℤ) [ZMOD primes b]) ∨
      ((r : ℤ) ≡ -(t : ℤ)-1 [ZMOD primes b]) ∨
      ((r : ℤ) ≡ -(b : ℤ)-1 [ZMOD primes b]) := by
  obtain ⟨hh,hJ,prod,_⟩ := genuine_geometry lower hp hm hn
  have tb : t≤b := by omega
  have semi : mass b=m*n := by rw [official_mass] at hp; exact_mod_cast hp
  obtain ⟨p,q,lp,pq,pp,qp,eq,dp,dq⟩ := split_gap (by omega) hh hJ prod semi hm hn
  have eqZ : primes b=(p : ℤ)*q := by rw [official_mass,eq]; push_cast; rfl
  have left : (p : ℤ) ∣ (b : ℤ)-t := by rw [← Nat.cast_sub tb]; exact_mod_cast dp
  have right : (q : ℤ) ∣ (b : ℤ)+t+1 := by exact_mod_cast dq
  rw [eqZ]
  exact FourResidues.four_triangular_residues_of_gap pp qp pq.ne (by omega) (by omega) left right

/-- At an actual three-way meeting, each earlier triangular upper prime sum
has a different residue modulo the lower prime sum. -/
theorem earlier_upper_triangle {b t m n p s r : ℕ} (lower : total t = others b)
    (hp : primes b = (m : ℤ)*n) (hm : m.Prime) (hn : n.Prime)
    (upper : primes p=total t) (previous : primes s=total r)
    (strict : primes s<primes p) : ¬ (primes b ∣ primes p-primes s) := by
  rw [upper, previous] at strict ⊢
  have hr : r<t := by
    by_contra! no
    have cmp := Nat.mul_le_mul no (Nat.succ_le_succ no)
    have cmp' : (t : ℤ)*(t+1)≤(r : ℤ)*(r+1) := by exact_mod_cast cmp
    linarith only [strict,twice_total r,twice_total t,cmp']
  exact genuine_least_triangle lower hp hm hn hr

#print axioms genuine_four_classes
#print axioms earlier_upper_triangle

end OMA.S_mo_212985.GenuineModulus
