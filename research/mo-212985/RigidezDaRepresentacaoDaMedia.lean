import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace OMA.S_mo_212985.PrimeBlockMean

private theorem representation_rigidity_with_factor {a b d A k N l c e f : ℕ}
    (coprime : a.Coprime b) (div_mean : b ∣ A) (div_deficit : a ∣ k)
    (factor_d : f ∣ d) (factor_l : f ∣ 2 * l) (factor_coprime : f.Coprime (a * b))
    (balance : d * N = 2 * (A + k)) (range : 2 * l * max A k < f * (a * b))
    (representation : l * N = b * c + a * e) :
    d * (b * c) = 2 * l * A ∧ d * (a * e) = 2 * l * k := by
  have sum : d * (b * c) + d * (a * e) = 2 * l * A + 2 * l * k := by
    calc
      _ = d * (b * c + a * e) := (Nat.mul_add _ _ _).symm
      _ = l * (d * N) := by rw [← representation]; ac_rfl
      _ = _ := by rw [balance]; ring
  have mean_bound := (Nat.mul_le_mul_left (2 * l) (le_max_left A k)).trans_lt range
  have deficit_bound := (Nat.mul_le_mul_left (2 * l) (le_max_right A k)).trans_lt range
  have bx : b ∣ d * (b * c) := dvd_mul_of_dvd_right (dvd_mul_right b c) d
  have by' : b ∣ 2 * l * A := dvd_mul_of_dvd_right div_mean (2 * l)
  have ax : a ∣ d * (a * e) := dvd_mul_of_dvd_right (dvd_mul_right a e) d
  have ay : a ∣ 2 * l * k := dvd_mul_of_dvd_right div_deficit (2 * l)
  have fx : f ∣ d * (b * c) := dvd_mul_of_dvd_left factor_d (b * c)
  have fy : f ∣ 2 * l * A := dvd_mul_of_dvd_left factor_l A
  have part : d * (b * c) = 2 * l * A := by
    apply le_antisymm
    · by_contra! gt
      have delta : d * (b * c) - 2 * l * A = 2 * l * k - d * (a * e) := by omega
      have multiple : a * b ∣ d * (b * c) - 2 * l * A :=
        coprime.mul_dvd_of_dvd_of_dvd (delta ▸ Nat.dvd_sub ay ax) (Nat.dvd_sub bx by')
      have strengthened := factor_coprime.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub fx fy) multiple
      have lower := Nat.le_of_dvd (by omega : 0 < d * (b * c) - 2 * l * A) strengthened
      omega
    · by_contra! gt
      have delta : 2 * l * A - d * (b * c) = d * (a * e) - 2 * l * k := by omega
      have multiple : a * b ∣ 2 * l * A - d * (b * c) :=
        coprime.mul_dvd_of_dvd_of_dvd (delta ▸ Nat.dvd_sub ax ay) (Nat.dvd_sub by' bx)
      have strengthened := factor_coprime.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub fy fx) multiple
      have lower := Nat.le_of_dvd (by omega : 0 < 2 * l * A - d * (b * c)) strengthened
      omega
  exact ⟨part, by omega⟩

/-- While the signed difference is smaller in magnitude than `a * b`,
the divisibilities fix the two summands separately. -/
theorem representation_rigidity {a b d A k N l c e : ℕ}
    (coprime : a.Coprime b) (div_mean : b ∣ A) (div_deficit : a ∣ k)
    (balance : d * N = 2 * (A + k)) (range : 2 * l * max A k < a * b)
    (representation : l * N = b * c + a * e) :
    d * (b * c) = 2 * l * A ∧ d * (a * e) = 2 * l * k :=
  representation_rigidity_with_factor coprime div_mean div_deficit (f := 1)
    (one_dvd _) (one_dvd _) (Nat.coprime_one_left _) balance (by simpa using range) representation

/-- With the denominator coprime to both bases, the interval grows by
the factor `gcd d (2 * l)`. -/
theorem representation_rigidity_gcd {a b d A k N l c e : ℕ}
    (bases : d.Coprime (a * b)) (coprime : a.Coprime b)
    (div_mean : b ∣ A) (div_deficit : a ∣ k)
    (balance : d * N = 2 * (A + k))
    (range : 2 * l * max A k < (d.gcd (2 * l)) * (a * b))
    (representation : l * N = b * c + a * e) :
    d * (b * c) = 2 * l * A ∧ d * (a * e) = 2 * l * k :=
  representation_rigidity_with_factor coprime div_mean div_deficit
    (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    (bases.of_dvd_left (Nat.gcd_dvd_left _ _)) balance range representation

private theorem representation_iff_of_rigidity {a b d A k N l : ℕ}
    (dpos : 0 < d) (denominator : d.Coprime A)
    (div_mean : b ∣ A) (div_deficit : a ∣ k) (balance : d * N = 2 * (A + k))
    (rigid : ∀ c e : ℕ, l * N = b * c + a * e →
      d * (b * c) = 2 * l * A ∧ d * (a * e) = 2 * l * k) :
    (∃ c e : ℕ, l * N = b * c + a * e) ↔ d ∣ 2 * l := by
  constructor
  · rintro ⟨c, e, representation⟩
    have parts := rigid c e representation
    exact denominator.dvd_of_dvd_mul_right (parts.1 ▸ dvd_mul_right d (b * c))
  · rintro ⟨j, j_eq⟩
    obtain ⟨u, u_eq⟩ := div_mean
    obtain ⟨v, v_eq⟩ := div_deficit
    refine ⟨j * u, j * v, Nat.eq_of_mul_eq_mul_left dpos ?_⟩
    calc
      d * (l * N) = l * (d * N) := by ac_rfl
      _ = (2 * l) * (A + k) := by rw [balance]; ring
      _ = d * (b * (j * u) + a * (j * v)) := by rw [j_eq, u_eq, v_eq]; ring

/-- The denominator condition also suffices outside the interval.
Its necessity here comes from `representation_rigidity`. -/
theorem representation_iff_denominator {a b d A k N l : ℕ}
    (dpos : 0 < d) (denominator : d.Coprime A)
    (coprime : a.Coprime b) (div_mean : b ∣ A) (div_deficit : a ∣ k)
    (balance : d * N = 2 * (A + k)) (range : 2 * l * max A k < a * b) :
    (∃ c e : ℕ, l * N = b * c + a * e) ↔ d ∣ 2 * l :=
  representation_iff_of_rigidity dpos denominator div_mean div_deficit balance
    (fun _ _ => representation_rigidity coprime div_mean div_deficit balance range)

/-- The same equivalence throughout the wider interval. -/
theorem representation_iff_denominator_gcd {a b d A k N l : ℕ}
    (dpos : 0 < d) (denominator : d.Coprime A)
    (bases : d.Coprime (a * b)) (coprime : a.Coprime b)
    (div_mean : b ∣ A) (div_deficit : a ∣ k) (balance : d * N = 2 * (A + k))
    (range : 2 * l * max A k < (d.gcd (2 * l)) * (a * b)) :
    (∃ c e : ℕ, l * N = b * c + a * e) ↔ d ∣ 2 * l :=
  representation_iff_of_rigidity dpos denominator div_mean div_deficit balance
    (fun _ _ => representation_rigidity_gcd bases coprime div_mean div_deficit balance range)

private theorem representation_unique_positive_of_rigidity {a b d A k N l c e : ℕ}
    (apos : 0 < a) (bpos : 0 < b) (dpos : 0 < d)
    (lpos : 0 < l) (Apos : 0 < A) (kpos : 0 < k)
    (rigid : ∀ c e : ℕ, l * N = b * c + a * e →
      d * (b * c) = 2 * l * A ∧ d * (a * e) = 2 * l * k)
    (representation : l * N = b * c + a * e) :
    0 < c ∧ 0 < e ∧ (∀ c' e' : ℕ, l * N = b * c' + a * e' → c' = c ∧ e' = e) := by
  have parts := rigid c e representation
  have cpos : 0 < c := by
    by_contra! nonpos
    have c_zero : c = 0 := by omega
    have h := Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) lpos) Apos)
    exact h (by simpa [c_zero] using parts.1.symm)
  have epos : 0 < e := by
    by_contra! nonpos
    have e_zero : e = 0 := by omega
    have h := Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) lpos) kpos)
    exact h (by simpa [e_zero] using parts.2.symm)
  refine ⟨cpos, epos, ?_⟩
  intro c' e' rep'
  have parts' := rigid c' e' rep'
  exact ⟨Nat.eq_of_mul_eq_mul_left bpos
    (Nat.eq_of_mul_eq_mul_left dpos (parts'.1.trans parts.1.symm)),
    Nat.eq_of_mul_eq_mul_left apos (Nat.eq_of_mul_eq_mul_left dpos (parts'.2.trans parts.2.symm))⟩

/-- The representation has strictly positive and uniquely determined coefficients. -/
theorem representation_unique_positive {a b d A k N l c e : ℕ}
    (apos : 0 < a) (bpos : 0 < b) (dpos : 0 < d)
    (lpos : 0 < l) (Apos : 0 < A) (kpos : 0 < k)
    (coprime : a.Coprime b) (div_mean : b ∣ A) (div_deficit : a ∣ k)
    (balance : d * N = 2 * (A + k)) (range : 2 * l * max A k < a * b)
    (representation : l * N = b * c + a * e) :
    0 < c ∧ 0 < e ∧ (∀ c' e' : ℕ, l * N = b * c' + a * e' → c' = c ∧ e' = e) :=
  representation_unique_positive_of_rigidity apos bpos dpos lpos Apos kpos
    (fun _ _ => representation_rigidity coprime div_mean div_deficit balance range) representation

/-- Positivity and uniqueness also hold throughout the wider interval. -/
theorem representation_unique_positive_gcd {a b d A k N l c e : ℕ}
    (apos : 0 < a) (bpos : 0 < b) (dpos : 0 < d)
    (lpos : 0 < l) (Apos : 0 < A) (kpos : 0 < k)
    (bases : d.Coprime (a * b)) (coprime : a.Coprime b)
    (div_mean : b ∣ A) (div_deficit : a ∣ k) (balance : d * N = 2 * (A + k))
    (range : 2 * l * max A k < (d.gcd (2 * l)) * (a * b))
    (representation : l * N = b * c + a * e) :
    0 < c ∧ 0 < e ∧ (∀ c' e' : ℕ, l * N = b * c' + a * e' → c' = c ∧ e' = e) :=
  representation_unique_positive_of_rigidity apos bpos dpos lpos Apos kpos
    (fun _ _ => representation_rigidity_gcd bases coprime div_mean div_deficit balance range)
    representation

/-- Every positive divisor of the original count `g * d` is in the wider
interval if twice each original numerator is less than `a * b`. -/
theorem gcd_range_of_dvd_count {a b d A k g l : ℕ}
    (dpos : 0 < d) (gpos : 0 < g) (count : l ∣ g * d)
    (range : 2 * g * max A k < a * b) :
    2 * l * max A k < (d.gcd (2 * l)) * (a * b) := by
  have divisor : l ∣ g * d.gcd l := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd count (dvd_mul_left l g)
  have gcd_dvd : d.gcd l ∣ d.gcd (2 * l) :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left l 2))
  have gcd_pos := Nat.gcd_pos_of_pos_left (2 * l) dpos
  have bound : l ≤ g * d.gcd (2 * l) :=
    Nat.le_of_dvd (Nat.mul_pos gpos gcd_pos) (divisor.trans (Nat.mul_dvd_mul_left _ gcd_dvd))
  calc
    2 * l * max A k ≤ 2 * (g * d.gcd (2 * l)) * max A k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ bound)
    _ = d.gcd (2 * l) * (2 * g * max A k) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left range gcd_pos

/-- In particular the entire set of divisors of the original count has the
same exact denominator test. Use `gcd_range_of_dvd_count` for uniqueness. -/
theorem representation_iff_denominator_of_dvd_count {a b d A k N g l : ℕ}
    (dpos : 0 < d) (gpos : 0 < g) (denominator : d.Coprime A)
    (bases : d.Coprime (a * b)) (coprime : a.Coprime b)
    (div_mean : b ∣ A) (div_deficit : a ∣ k) (balance : d * N = 2 * (A + k))
    (count : l ∣ g * d) (range : 2 * g * max A k < a * b) :
    (∃ c e : ℕ, l * N = b * c + a * e) ↔ d ∣ 2 * l :=
  representation_iff_denominator_gcd dpos denominator bases coprime div_mean div_deficit balance
    (gcd_range_of_dvd_count dpos gpos count range)

/-- With a positive midpoint deficit less than half the divisor `a`,
the unscaled midpoint numerator is a gap in the semigroup. -/
theorem midpoint_not_representable {a b d A k N : ℕ}
    (dpos : 0 < d) (kpos : 0 < k) (denominator : d.Coprime A)
    (coprime : a.Coprime b) (div_mean : b ∣ A) (div_deficit : a ∣ k)
    (balance : d * N = 2 * (A + k)) (range : 2 * max A k < a * b)
    (deficit : 2 * k < d * a) : ¬ ∃ c e : ℕ, N = b * c + a * e := by
  intro rep
  have test := representation_iff_denominator (l := 1) dpos denominator coprime div_mean
    div_deficit balance (by simpa using range)
  have divides : d ∣ 2 := by simpa using test.mp (by simpa using rep)
  have dle : d ≤ 2 := Nat.le_of_dvd (by decide) divides
  have ale : a ≤ k := Nat.le_of_dvd kpos div_deficit
  have bound : d * a ≤ 2 * k :=
    (Nat.mul_le_mul_right _ dle).trans (Nat.mul_le_mul_left _ ale)
  exact (not_lt_of_ge bound) deficit

#print axioms representation_rigidity
#print axioms representation_iff_denominator
#print axioms representation_unique_positive
#print axioms representation_rigidity_gcd
#print axioms representation_iff_denominator_gcd
#print axioms representation_unique_positive_gcd
#print axioms gcd_range_of_dvd_count
#print axioms representation_iff_denominator_of_dvd_count
#print axioms midpoint_not_representable

end OMA.S_mo_212985.PrimeBlockMean
