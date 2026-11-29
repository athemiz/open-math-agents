import Mathlib

namespace OMA.S_mo_212985.WitnessCompleteness

/-- An interval of d successive prefix residues increasing by one contains
a zero. The starting integer can be arbitrary. -/
theorem zero_in_run {d : ℕ} (hd : 0<d) (a : ℤ) (valueAt : ℕ → ℤ)
    (run : ∀ k < d, valueAt k ≡ a+k [ZMOD (d : ℤ)]) :
    ∃ k < d, (d : ℤ) ∣ valueAt k := by
  have pos : (0 : ℤ)<d := by exact_mod_cast hd
  let k := ((-a) % (d : ℤ)).toNat
  have eq : (k : ℤ)=(-a)%(d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne')
  have small : k<d := by
    have h := Int.emod_lt_of_pos (-a) pos
    omega
  have congr := run k small
  have kclass : (k : ℤ) ≡ -a [ZMOD (d : ℤ)] := by
    rw [eq]; exact Int.mod_modEq _ _
  have z : valueAt k ≡ 0 [ZMOD (d : ℤ)] := by simpa using congr.trans (kclass.add_left a)
  exact ⟨k, small, Int.modEq_zero_iff_dvd.mp z⟩

/-- If an increasing prefix sequence has arbitrarily late multiples of the
target, a strict miss in [Y,2Y) is equivalent to divisibility witnesses in
arbitrarily late blocks, using one of two given coprime target factors. -/
theorem complete_at_anchors {Y a b j : ℕ} {S : ℕ → ℕ}
    (cop : a.Coprime b) (factor : a*b=Y) (mono : Monotone S)
    (low : Y≤S j) (high : S j<2*Y)
    (anchors : ∀ n, ∃ k, n<k ∧ Y ∣ S k) :
    S j≠Y ↔ ∀ n, ∃ k, n<k ∧ j<k ∧ Y ∣ S k ∧
      ∃ d, (d=a ∨ d=b) ∧ d ∣ S k ∧ ¬ d ∣ S k-S j := by
  have da : a ∣ Y := factor ▸ dvd_mul_right a b
  have db : b ∣ Y := factor ▸ dvd_mul_left b a
  constructor
  · intro miss n
    have missed : ¬ Y ∣ S j := by
      rintro ⟨z,hz⟩
      have two : z<2 := by
        by_contra! big
        have h := Nat.mul_le_mul_left Y big
        rw [hz] at high
        omega
      interval_cases z <;> simp_all
    have bad : ¬ a ∣ S j ∨ ¬ b ∣ S j := by
      by_contra! both
      exact missed (factor ▸ cop.mul_dvd_of_dvd_of_dvd both.1 both.2)
    obtain ⟨k,hk,div⟩ := anchors (max n j)
    have jlt : j<k := by omega
    refine ⟨k,by omega,jlt,div,?_⟩
    have select (d : ℕ) (part : d ∣ Y) (fail : ¬ d ∣ S j) : ¬ d ∣ S k-S j := by
      intro delta
      have h := Nat.dvd_sub (part.trans div) delta
      rw [Nat.sub_sub_self (mono jlt.le)] at h
      exact fail h
    rcases bad with fa | fb
    · exact ⟨a,Or.inl rfl,da.trans div,select a da fa⟩
    · exact ⟨b,Or.inr rfl,db.trans div,select b db fb⟩
  · intro future equal
    obtain ⟨k,_,_,_,d,side,multiple,fail⟩ := future j
    have part : d ∣ Y := side.elim (fun h => h ▸ da) (fun h => h ▸ db)
    exact fail (Nat.dvd_sub multiple (equal ▸ part))

#print axioms zero_in_run
#print axioms complete_at_anchors

end OMA.S_mo_212985.WitnessCompleteness
