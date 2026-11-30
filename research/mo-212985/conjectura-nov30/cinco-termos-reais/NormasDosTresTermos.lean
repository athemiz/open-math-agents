import NormasDoIntervaloPrimo
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

namespace MO212985.ThreeTermNorms

open OMA.S_mo_212985.IntervalNorms (lowerNorm inert_does_not_divide_primitive)

def normTwo (a b : ℤ) : ℤ := a^2 - 2*b^2

/-- An inert prime has even valuation in any integral norm from the quadratic form. -/
theorem even_norm_valuation {q : ℕ} (prime : q.Prime)
    (nonsquare : ¬ ∃ r : ZMod q, r^2 = 2) (a b : ℤ) :
    Even (padicValInt q (normTwo a b)) := by
  by_cases zero : a.gcd b = 0
  · obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.mp zero
    simp [normTwo]
  let g := a.gcd b
  obtain ⟨x, y, primitive, hx, hy⟩ := Int.exists_gcd_one (Nat.pos_of_ne_zero zero)
  have scale : normTwo a b = (g : ℤ)^2 * normTwo x y := by
    calc
      normTwo a b = normTwo (x*(g : ℤ)) (y*(g : ℤ)) := congrArg₂ normTwo hx hy
      _ = (g : ℤ)^2 * normTwo x y := by unfold normTwo; ring
  have not_dvd : ¬ (q : ℤ) ∣ normTwo x y := by
    rw [show normTwo x y = - lowerNorm y x by unfold normTwo lowerNorm; ring, dvd_neg]
    exact (inert_does_not_divide_primitive prime nonsquare
      (by simpa only [Int.gcd_comm] using primitive : y.gcd x = 1)).1
  have hg : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr zero
  have value : normTwo x y ≠ 0 := by
    intro h
    exact not_dvd (h ▸ dvd_zero _)
  let _ : Fact q.Prime := ⟨prime⟩
  rw [scale, padicValInt.mul (pow_ne_zero _ hg) value, padicValInt.eq_zero_of_not_dvd not_dvd,
    add_zero, pow_two, padicValInt.mul hg hg]
  exact ⟨_, rfl⟩

def squareProduct (x y : ℤ) : ℤ :=
  (2*x^2-y^2)*(2*y^2-x^2)*(9*y^2-8*x^2)

def massProduct (S U : ℤ) : ℤ :=
  (8*(S-U)+1)*(8*(S+2*U)+1)*(8*(S+9*U)+1)

/-- The product of the three signed factors is itself one integral norm. -/
theorem square_product_is_norm (x y : ℤ) :
    squareProduct x y = normTwo (x*(4*x^2+13*y^2)) (3*y*(3*x^2+y^2)) := by
  unfold squareProduct normTwo
  ring

theorem mass_product_eq_square_product {S U x y : ℤ}
    (hx : x^2 = 8*S+1) (hy : y^2 = x^2+8*U) :
    massProduct S U = squareProduct x y := by
  unfold massProduct squareProduct
  rw [hy, hx]
  ring

/-- The product built from the two masses has even valuation at every inert prime. -/
theorem even_mass_product_valuation {q : ℕ} {S U x y : ℤ} (prime : q.Prime)
    (nonsquare : ¬ ∃ r : ZMod q, r^2 = 2)
    (hx : x^2 = 8*S+1) (hy : y^2 = x^2+8*U) :
    Even (padicValInt q (massProduct S U)) := by
  rw [mass_product_eq_square_product hx hy, square_product_is_norm]
  exact even_norm_valuation prime nonsquare _ _

theorem two_nonsquare_of_mod_eight {q : ℕ} (prime : q.Prime)
    (inert : q % 8 = 3 ∨ q % 8 = 5) : ¬ ∃ r : ZMod q, r^2 = 2 := by
  let _ : Fact q.Prime := ⟨prime⟩
  rintro ⟨r, hr⟩
  have square : IsSquare (2 : ZMod q) := ⟨r, by simpa only [pow_two] using hr.symm⟩
  have classes := (ZMod.exists_sq_eq_two_iff (show q ≠ 2 by omega)).mp square
  omega

theorem valuation_eq_of_dvd_and_not_next {q e : ℕ} {n : ℤ} (prime : q.Prime)
    (dvd : (q : ℤ)^e ∣ n) (not_next : ¬ (q : ℤ)^(e+1) ∣ n) :
    padicValInt q n = e := by
  let _ : Fact q.Prime := ⟨prime⟩
  have nonzero : n ≠ 0 := by
    rintro rfl
    exact not_next (dvd_zero _)
  have le : e ≤ padicValInt q n :=
    ((padicValInt_dvd_iff e n).mp dvd).resolve_left nonzero
  have upper : ¬ e+1 ≤ padicValInt q n :=
    fun h => not_next ((padicValInt_dvd_iff (e+1) n).mpr (Or.inr h))
  omega

/-- An odd exact exponent at an inert prime excludes the two square equations. -/
theorem reject_odd_valuation {q e : ℕ} {S U x y : ℤ} (prime : q.Prime)
    (inert : q % 8 = 3 ∨ q % 8 = 5) (odd : e % 2 = 1)
    (dvd : (q : ℤ)^e ∣ massProduct S U)
    (not_next : ¬ (q : ℤ)^(e+1) ∣ massProduct S U)
    (hx : x^2 = 8*S+1) (hy : y^2 = x^2+8*U) : False := by
  have parity := even_mass_product_valuation prime (two_nonsquare_of_mod_eight prime inert) hx hy
  rw [valuation_eq_of_dvd_and_not_next prime dvd not_next] at parity
  obtain ⟨k, eq⟩ := parity
  omega

structure Witness where
  B : ℕ
  S : ℤ
  U : ℤ
  q : ℕ
  exponent : ℕ

/-- The positive prime/nonprime overlaps after 28 in the archived list. -/
def archivedWitnesses : List Witness :=
  [⟨414, 71208, 14697, 11, 1⟩,
   ⟨423, 74139, 15537, 5, 1⟩,
   ⟨142511, 9260197734, 894566082, 5, 1⟩,
   ⟨164637, 12374540078, 1178213125, 3, 3⟩,
   ⟨4031808, 7574780746329, 552959144007, 5, 1⟩,
   ⟨4878612, 11101148723618, 799281238960, 3, 3⟩,
   ⟨14793444, 102581905748236, 6841094339054, 3, 1⟩,
   ⟨83961758, 3325997869054417, 198790576151744, 3, 3⟩,
   ⟨77569266495, 2886018916559052244845, 122476635765897180915, 19, 1⟩,
   ⟨310800308114, 46437379006448216748610, 1861036755585850523945, 13, 1⟩,
   ⟨499848655087, 120197329614203475099994, 4727009382187794716334, 3, 3⟩]

def Witness.Checks (row : Witness) : Prop :=
  row.q.Prime ∧ (row.q % 8 = 3 ∨ row.q % 8 = 5) ∧ row.exponent % 2 = 1 ∧
    (row.q : ℤ)^row.exponent ∣ massProduct row.S row.U ∧
    (¬ (row.q : ℤ)^(row.exponent+1) ∣ massProduct row.S row.U) ∧
    2*(row.S+row.U) = (row.B : ℤ)*((row.B : ℤ)+1)

instance (row : Witness) : Decidable row.Checks := by
  unfold Witness.Checks
  infer_instance

private theorem archived_checks :
    archivedWitnesses.all (fun row => decide row.Checks) = true := by decide

private theorem checked_row {row : Witness} (member : row ∈ archivedWitnesses) :
    row.Checks :=
  of_decide_eq_true (List.all_eq_true.mp archived_checks row member)

/-- Each supplied mass pair is excluded by its checked odd prime-power witness. -/
theorem reject_archived_row {row : Witness} (member : row ∈ archivedWitnesses) {x y : ℤ}
    (hx : x^2 = 8*row.S+1) (hy : y^2 = x^2+8*row.U) : False := by
  obtain ⟨prime, inert, odd, divides, not_next, _⟩ := checked_row member
  exact reject_odd_valuation prime inert odd divides not_next hx hy

/-- None of the eleven listed prime/nonprime overlaps is triangular. -/
theorem reject_archived_triangular_mass {row : Witness} (member : row ∈ archivedWitnesses)
    (t : ℤ) : t*(t+1) ≠ 2*row.S := by
  intro htriangle
  obtain ⟨_, _, _, _, _, hB⟩ := checked_row member
  have hx : (2*t+1)^2 = 8*row.S+1 := by nlinarith only [htriangle]
  have hy : (2*(row.B : ℤ)+1)^2 = (2*t+1)^2+8*row.U := by nlinarith only [hx, hB]
  exact reject_archived_row member hx hy

#print axioms even_norm_valuation
#print axioms even_mass_product_valuation
#print axioms reject_archived_triangular_mass

end MO212985.ThreeTermNorms
