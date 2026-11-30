import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace MO212985.CubicResidues

/-- Being a cube here means an exact third power, including zero. -/
def IsCube {F : Type*} [Monoid F] (x : F) : Prop :=
  ∃ t : F, t ^ 3 = x

/-- The two square roots of the trace discriminant give reciprocal quotients.
The radical is the same in the original numerator and the prescribed quotient. -/
theorem quotient_eq_or_inv {F : Type*} [Field F] {z c r : F}
    (hTwo : (2 : F) ≠ 0) (hTrace : z ^ 2 = c ^ 2) :
    ((z + r) / 2) / ((z - r) / 2) = (c + r) / (c - r) ∨
    ((z + r) / 2) / ((z - r) / 2) = ((c + r) / (c - r))⁻¹ := by
  simp only [div_div_div_cancel_right₀ hTwo]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hTrace with rfl | hz
  · exact Or.inl rfl
  · right
    rw [hz, inv_div]
    rw [show -c + r = -(c - r) by ring, show -c - r = -(c + r) by ring, neg_div_neg_eq]

private theorem cube_inv {F : Type*} [Field F] {w : F} (h : IsCube w) :
    IsCube w⁻¹ := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨x⁻¹, by rw [inv_pow]⟩

/-- A solution with the prescribed reduced coefficient cannot have a cubic quotient
if the quotient of the local trace root is noncubic. The norm identity supplies
the trace-square equation, so no trace is prescribed for the hypothetical solution. -/
theorem not_cube_of_prescribed_coefficient {F : Type*} [Field F]
    {z c d b v n : F} (hTwo : (2 : F) ≠ 0)
    (hRoot : c ^ 2 = (v * d) ^ 2 + 4 * n)
    (hCoefficient : b = v)
    (hNorm : ((z + b * d) / 2) * ((z - b * d) / 2) = n)
    (hNoncube : ¬ IsCube ((c + v * d) / (c - v * d))) :
    ¬ IsCube (((z + b * d) / 2) / ((z - b * d) / 2)) := by
  subst b
  have hNorm' : (z + v * d) * (z - v * d) = 4 * n := calc
    (z + v * d) * (z - v * d) =
        ((z + v * d) / 2) * ((z - v * d) / 2) * (2 * 2) := by
          field_simp [hTwo]
    _ = 4 * n := by rw [hNorm]; ring
  have hTrace : z ^ 2 = c ^ 2 := by
    rw [hRoot, ← hNorm']
    ring
  intro hCube
  rcases quotient_eq_or_inv hTwo (r := v * d) hTrace with hq | hq
  · rw [hq] at hCube
    exact hNoncube hCube
  · rw [hq] at hCube
    exact hNoncube (by simpa using cube_inv hCube)

theorem prime_146983 : Nat.Prime 146983 := by norm_num

local instance : Fact (Nat.Prime 146983) := ⟨prime_146983⟩

theorem square_roots_146983 :
    (17985 : ZMod 146983) ^ 2 = 1273489 ∧
    (6248 : ZMod 146983) ^ 2 = 1262873 ∧
    (48641 : ZMod 146983) ^ 2 = 1284377 := by
  constructor
  · reduce_mod_char
  · constructor <;> reduce_mod_char

theorem target_quotients_146983 :
    (17985 + 6248 : ZMod 146983) / (17985 - 6248) = 26864 ∧
    (17985 + 48641 : ZMod 146983) / (17985 - 48641) = 129097 := by
  constructor
  · have hn : (17985 - 6248 : ZMod 146983) ≠ 0 := by decide
    apply (div_eq_iff hn).2
    reduce_mod_char
  · have hn : (17985 - 48641 : ZMod 146983) ≠ 0 := by decide
    apply (div_eq_iff hn).2
    reduce_mod_char

theorem cubic_symbols_146983 :
    (26864 : ZMod 146983) ^ 48994 = 94322 ∧
    (129097 : ZMod 146983) ^ 48994 = 52660 := by
  constructor <;> reduce_mod_char

private theorem not_cube_of_cubic_symbol {w a : ZMod 146983}
    (h : w ^ 48994 = a) (h₀ : a ≠ 0) (h₁ : a ≠ 1) : ¬ IsCube w := by
  rintro ⟨x, rfl⟩
  have hExponent : (3 : ℕ) * 48994 = 146983 - 1 := by norm_num
  rw [← pow_mul, hExponent] at h
  rw [ZMod.pow_card_sub_one] at h
  split_ifs at h
  · exact h₁ h.symm
  · exact h₀ h.symm

theorem target_noncubes_146983 :
    ¬ IsCube ((17985 + 6248 : ZMod 146983) / (17985 - 6248)) ∧
    ¬ IsCube ((17985 + 48641 : ZMod 146983) / (17985 - 48641)) := by
  rw [target_quotients_146983.1, target_quotients_146983.2]
  exact ⟨not_cube_of_cubic_symbol cubic_symbols_146983.1 (by decide) (by decide),
    not_cube_of_cubic_symbol cubic_symbols_146983.2 (by decide) (by decide)⟩

theorem generator_cubes_146983 :
    IsCube (3828 : ZMod 146983) ∧ IsCube (24532 : ZMod 146983) ∧
    IsCube (36304 : ZMod 146983) ∧ IsCube (107727 : ZMod 146983) ∧
    IsCube (116466 : ZMod 146983) := by
  refine ⟨⟨32987, ?_⟩, ⟨3716, ?_⟩, ⟨61508, ?_⟩, ⟨9373, ?_⟩, ⟨10623, ?_⟩⟩ <;>
    reduce_mod_char

-- These trace and radical-coefficient pairs are the data in generators.json.
private def minusOrdinary : ℤ × ℤ :=
  (-63113631543673046094446445897716287787498156900865176385049301751287421984076486084912323497686652250293116087449064370282234478672473528086632101767006111114591005984969844841452990471902309063211936322580179010352898707780892325961356203861166,
    -56162099034003192535063870395208179951835901343500856173665717738545504986205928468609378024262842537215805645996651569770061865564504205807232199298742658985930184590032536996632306666936282899897283649669340937269523081056496239289566834168)

private def minusAtTwo : ℤ × ℤ :=
  (387490254370585722886564679884306921,
    -344810867452825668468029650083957)

private def plusOrdinary : ℤ × ℤ :=
  (4386543969098285737806374977658640255220117075287148166789308453791269733966932685921913633551068033305557845835833365829358636649026,
    3870581593575893601958565457624574043699535137024371441978919016092866695107412150912971624558915454963047252956599410938511087344)

private def plusAtTwo : ℤ × ℤ :=
  (-2427376348286683011077048269,
    2141858894051219910739145)

private def plusAtStep : ℤ × ℤ :=
  (598982346748595272,
    528527711687018)

private def unitReduction (g : ℤ × ℤ) (r : ZMod 146983) : ZMod 146983 :=
  ((g.1 : ZMod 146983) + (g.2 : ZMod 146983) * r) / 2

private def ratioReduction (g : ℤ × ℤ) (r : ZMod 146983) : ZMod 146983 :=
  ((g.1 : ZMod 146983) + (g.2 : ZMod 146983) * r) /
    ((g.1 : ZMod 146983) - (g.2 : ZMod 146983) * r)

/-- Reduce the five exact pairs before applying the cubic tests above. -/
theorem exact_generator_reductions_146983 :
    unitReduction minusOrdinary 6248 = 3828 ∧
    ratioReduction minusAtTwo 6248 = 24532 ∧
    unitReduction plusOrdinary 48641 = 36304 ∧
    ratioReduction plusAtTwo 48641 = 107727 ∧
    ratioReduction plusAtStep 48641 = 116466 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [unitReduction, ratioReduction, minusOrdinary, minusAtTwo, plusOrdinary,
      plusAtTwo, plusAtStep] <;>
    refine (div_eq_iff ?_).2 ?_ <;> reduce_mod_char <;> decide

/-- The same local trace gives the prescribed signed norms. -/
theorem local_norms_146983 :
    ((17985 + 6248 : ZMod 146983) / 2) * ((17985 - 6248) / 2) = 2654 ∧
    ((17985 + 48641 : ZMod 146983) / 2) * ((17985 - 48641) / 2) = -2722 := by
  have hTwo : (2 : ZMod 146983) ≠ 0 := by decide
  constructor <;> field_simp [hTwo] <;> reduce_mod_char

/-- At the certified prime, either signed norm with the required residue of
the radical term forces a noncubic quotient, for any trace. -/
theorem prescribed_obstructions_146983 :
    (∀ z : ZMod 146983,
      ((z + 6248) / 2) * ((z - 6248) / 2) = 2654 →
      ¬ IsCube (((z + 6248) / 2) / ((z - 6248) / 2))) ∧
    (∀ z : ZMod 146983,
      ((z + 48641) / 2) * ((z - 48641) / 2) = -2722 →
      ¬ IsCube (((z + 48641) / 2) / ((z - 48641) / 2))) := by
  have hTwo : (2 : ZMod 146983) ≠ 0 := by decide
  constructor
  · intro z hz
    have hRoot : (17985 : ZMod 146983) ^ 2 = (1 * 6248) ^ 2 + 4 * 2654 := by
      reduce_mod_char
    simpa only [one_mul] using
      (not_cube_of_prescribed_coefficient hTwo hRoot rfl
        (show ((z + 1 * 6248) / 2) * ((z - 1 * 6248) / 2) = 2654 by simpa using hz)
        (by simpa only [one_mul] using target_noncubes_146983.1))
  · intro z hz
    have hRoot : (17985 : ZMod 146983) ^ 2 = (1 * 48641) ^ 2 + 4 * (-2722) := by
      reduce_mod_char
    simpa only [one_mul] using
      (not_cube_of_prescribed_coefficient hTwo hRoot rfl
        (show ((z + 1 * 48641) / 2) * ((z - 1 * 48641) / 2) = -2722 by simpa using hz)
        (by simpa only [one_mul] using target_noncubes_146983.2))

end MO212985.CubicResidues

#print axioms MO212985.CubicResidues.quotient_eq_or_inv
#print axioms MO212985.CubicResidues.not_cube_of_prescribed_coefficient
#print axioms MO212985.CubicResidues.square_roots_146983
#print axioms MO212985.CubicResidues.target_noncubes_146983
#print axioms MO212985.CubicResidues.generator_cubes_146983
#print axioms MO212985.CubicResidues.exact_generator_reductions_146983
#print axioms MO212985.CubicResidues.local_norms_146983
#print axioms MO212985.CubicResidues.prescribed_obstructions_146983
