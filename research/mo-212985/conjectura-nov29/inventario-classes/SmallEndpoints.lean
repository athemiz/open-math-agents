import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Pell
import Mathlib.Tactic

namespace PrefixSums.SmallEndpoints

/-- A verified fundamental unit and one omitted center suffice to bound the exponent. -/
theorem covers_bounded_cutoff {d B y bound : ℤ} {seed : Pell.Solution₁ (8*d)}
    (hd : 0 < d) (hseed : Pell.IsFundamental seed) (last : ℕ)
    (hB : 0 < B) (hy : 0 < y) (hBound : B ≤ bound)
    (htri : B*(B+1) = 2*d*y^2)
    (hOmitted : 2*bound+1 < (seed^(last+1)).x) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ last ∧ (seed^n).x = 2*B+1 ∧ (seed^n).y = y := by
  let actual : Pell.Solution₁ (8*d) := Pell.Solution₁.mk (2*B+1) y (by nlinarith [htri])
  obtain ⟨n, hn⟩ := hseed.eq_pow_of_nonneg (a := actual)
    (show 0 < 2*B+1 by omega) hy.le
  have hx : (seed^n).x = 2*B+1 := (congrArg Pell.Solution₁.x hn).symm
  have hactualY : (seed^n).y = y := (congrArg Pell.Solution₁.y hn).symm
  refine ⟨n, ?_, ?_, hx, hactualY⟩
  · cases n with
    | zero =>
      have hzero : (0 : ℤ) = y := by simpa using hactualY
      omega
    | succ n => omega
  · by_contra! hnlarge
    have htime : ((last+1 : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hnlarge
    have hyrange := hseed.y_strictMono.monotone htime
    have hyzero := hseed.y_strictMono.monotone
      (show (0 : ℤ) ≤ ((last+1 : ℕ) : ℤ) by positivity)
    simp only [zpow_zero, Pell.Solution₁.y_one, zpow_natCast, hactualY] at hyrange hyzero
    have hsquares := mul_self_le_mul_self hyzero hyrange
    have hnorm := (seed^(last+1)).prop
    have hYsq := mul_le_mul_of_nonneg_left hsquares (show 0 ≤ 8*d by positivity)
    have xlt : 2*B+1 < (seed^(last+1)).x := by omega
    have xlt' := mul_self_lt_mul_self (show 0 ≤ 2*B+1 by omega) xlt
    nlinarith only [hYsq, hnorm, xlt', htri]

/-- The degenerate radicand for squarefree part 2 has no positive candidate. -/
theorem no_part_two (B y : ℤ) (hB : 0 < B) (hy : 0 < y) :
    B*(B+1) ≠ 4*y^2 := by
  intro h
  by_cases hle : 2*B+1 ≤ 4*y
  · nlinarith [mul_self_le_mul_self (by omega : 0 ≤ 2*B+1) hle]
  · have hlt : 4*y+1 ≤ 2*B+1 := by omega
    nlinarith [mul_self_le_mul_self (by omega : 0 ≤ 4*y+1) hlt]

/-- A prime cutoff beyond the class bound cannot occur in that class. -/
theorem no_large_prime_cutoff {p d y : ℕ} (hPrime : Nat.Prime p)
    (hp : 2 < p) (hd : 0 < d) (hsmall : d < p) :
    p*(p+1) ≠ 2*d*y^2 := by
  intro h
  have hdiv : p ∣ p*(p+1) := dvd_mul_right p (p+1)
  rw [h] at hdiv
  have hpTwo : ¬ p ∣ 2 := fun hdiv => (not_le_of_gt hp) (Nat.le_of_dvd (by decide) hdiv)
  have hpD : ¬ p ∣ d := fun hdiv => (not_le_of_gt hsmall) (Nat.le_of_dvd hd hdiv)
  have hySquare : p ∣ y^2 := (hPrime.dvd_mul.mp hdiv).resolve_left
    (fun hdiv => (hPrime.dvd_mul.mp hdiv).elim hpTwo hpD)
  have hY : p ∣ y := by
    rw [pow_two, hPrime.dvd_mul] at hySquare
    exact hySquare.elim id id
  obtain ⟨z, hz⟩ := hY
  have hPP : p*p ∣ p*(p+1) := by
    rw [h, hz]
    exact ⟨2*d*z^2, by ring⟩
  have hPNext := Nat.dvd_of_mul_dvd_mul_left hPrime.pos hPP
  exact hPrime.not_dvd_one (by simpa using Nat.dvd_sub hPNext (dvd_refl p))

/-- A true triangular value passes the exact integer discriminant test used in the audit. -/
theorem square_discriminant (t : ℕ) :
    (8*(t*(t+1)/2)+1).sqrt^2 = 8*(t*(t+1)/2)+1 := by
  have hmod : t*(t+1) % 2 = 0 := by
    by_cases h : t % 2 = 0
    · simp [Nat.mul_mod, h]
    · have hnext : (t+1) % 2 = 0 := by omega
      simp [Nat.mul_mod, hnext]
  have hdiv := Nat.mod_add_div (t*(t+1)) 2
  rw [hmod, zero_add] at hdiv
  have hsq : 8*(t*(t+1)/2)+1 = (2*t+1)^2 := by nlinarith only [hdiv]
  rw [hsq, Nat.sqrt_eq']

/-- The numerical unit and stopping records in the independently generated inventory. -/
def familyTable : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (1, 3, 1, 18, 87784138523761), (3, 5, 1, 14, 214682365584962), (5, 19, 3, 8, 41047124680809), (6, 7, 1, 12, 185599261804323),
  (7, 15, 2, 9, 145988618630624), (10, 9, 1, 11, 278644263554880), (11, 197, 21, 5, 935191505971800), (13, 51, 5, 7, 2926896668841600),
  (14, 127, 12, 5, 67127723308800), (15, 11, 1, 10, 142786923879605), (17, 35, 3, 7, 143884847030400), (19, 37, 3, 7, 224470421981568),
  (21, 13, 1, 10, 902743108066806), (22, 199, 15, 5, 993623812196400), (23, 24335, 1794, 3, 1402766523033033600), (26, 649, 45, 4, 921111452633124),
  (29, 19603, 1287, 3, 590677121577917088), (30, 31, 2, 7, 54471499791360), (31, 63, 4, 6, 125991811008031), (33, 65, 4, 6, 156806323914272),
  (34, 33, 2, 7, 89844938523648), (35, 251, 15, 5, 4000847256567000), (37, 3699, 215, 3, 748854225770400), (38, 57799, 3315, 2, 386181059220099),
  (39, 53, 3, 6, 37567341695546), (41, 163, 9, 5, 300068971605000), (42, 55, 3, 6, 48689748233307), (43, 10405, 561, 3, 46884396003746400),
  (46, 1151, 60, 4, 16160924277389375), (47, 2143295, 110532, 2, 19691366167745579807), (51, 101, 5, 6, 3430244589962450), (53, 32080051, 1557945, 1, 1029129672162600),
  (55, 21, 1, 8, 101150014072810), (57, 1025, 48, 4, 9051254934221312), (58, 9801, 455, 3, 36909787392878400), (59, 306917, 14127, 2, 57821962685934050),
  (61, 243, 11, 5, 3294174431220200), (62, 4620799, 207480, 2, 197324598751088953599), (65, 6499, 285, 3, 7135856844948000), (66, 23, 1, 8, 229568340458699),
  (67, 145925, 6303, 2, 6214684726437362), (69, 47, 2, 7, 1522542997129728), (70, 71, 3, 6, 290942818246115), (71, 143, 6, 5, 136805749567200),
  (73, 145, 6, 5, 148695221224224), (74, 73, 3, 6, 353400671494116), (77, 21295, 858, 3, 822565646997494400), (78, 25, 1, 8, 486525545937612),
  (79, 7743, 308, 3, 14377951726161408), (82, 2049, 80, 3, 70506267033600), (83, 1700902565, 66007821, 1, 2893069535623579224), (85, 339, 13, 5, 24283568279395880),
  (86, 24248647, 924471, 1, 587996881330608), (87, 1451, 55, 4, 51454906258893125), (89, 1601, 60, 4, 84148510848020000), (91, 27, 1, 8, 973066994538925),
  (93, 7501, 275, 3, 12663001125060000), (94, 4607, 168, 3, 1801908856516608), (95, 52021, 1887, 2, 281556841532490), (97, 195, 7, 5, 879651238977224)
]

private def cutoffBound : ℕ := 36000000000000

private def recurrence (r x y : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n+1 =>
    let (a, b) := recurrence r x y n
    (x*a + r*y*b, y*a + x*b)

private def classTest (d : ℕ) : Bool :=
  (List.range d).all fun i => !decide ((i+2)^2 ∣ d)

private def admissibleOrbit (row : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (d, x, y, count, omitted) := row
  let r := 8*d
  decide (0 < x ∧ 0 < y ∧ x^2 = r*y^2+1) &&
  (List.range count).all (fun i =>
    let (center, coeff) := recurrence r x y (i+1)
    decide (center % 2 = 1 ∧ 0 < coeff ∧ center ≤ 2*cutoffBound+1 ∧
      center^2 = r*coeff^2+1)) &&
  decide ((recurrence r x y (count+1)).1 = 2*omitted+1 ∧ cutoffBound < omitted)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
/-- The kernel checks the class list, all included cutoffs and every stopping cutoff.
Fundamentality of the displayed units is supplied by the continued-fraction enumeration. -/
theorem family_table_arithmetic :
    familyTable.map Prod.fst =
      ((List.range 97).map (·+1)).filter (fun d => d != 2 && classTest d) ∧
    familyTable.all admissibleOrbit = true ∧
    (familyTable.map fun row => row.2.2.2.1).sum = 326 := by decide

#print axioms family_table_arithmetic
#print axioms covers_bounded_cutoff
#print axioms no_part_two
#print axioms no_large_prime_cutoff
#print axioms square_discriminant

end PrefixSums.SmallEndpoints
