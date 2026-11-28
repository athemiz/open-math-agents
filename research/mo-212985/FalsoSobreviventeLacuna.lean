import CertificadoDezesseis
import CemTrilhoesParte1
import CemTrilhoesParte2
import CemTrilhoesParte3
import RestoNoUltimoPrimo

namespace OMA.S_mo_212985.TerminalGap

open Progress BitSieve TerminalRemainder TwoSquareTest
open BitSieve.Certified.HundredTrillion
open Lean Elab Term Tactic

set_option maxRecDepth 160000
set_option maxHeartbeats 0

/-- Read an existing kernel-checked checkpoint. The module name may include
the directory prefix depending on how the certificate was built. -/
private def savedDecl (mod area suffix : Name) : CoreM Expr := do
  let env ← getEnv
  let name := area ++ suffix
  let choices := [mod, "work".toName ++ mod, "outputs".toName ++ mod]
  let possible := choices.map (fun m => mkPrivateNameCore m name)
  let some result := possible.find? env.contains | throwError "missing certificate member {name}"
  return mkConst result

local elab "sixteen_saved " suffix:ident : term =>
  savedDecl "CertificadoDezesseis".toName
    "OMA.S_mo_212985.BitSieve.Certified.Sixteen".toName suffix.getId

local elab "trillion_saved " suffix:ident : term =>
  savedDecl "CemTrilhoesParte3".toName
    "OMA.S_mo_212985.BitSieve.Certified.HundredTrillion".toName suffix.getId

local elab "remainder_saved " suffix:ident : term =>
  savedDecl "RestoNoUltimoPrimo".toName
    "OMA.S_mo_212985.TerminalRemainder".toName suffix.getId

local elab "reuse_steps " mod:str area:str base:num count:num prior:ident : tactic => withMainContext do
  let mut proof ← Lean.Elab.Tactic.elabTerm prior none
  for i in [:count.getNat] do
    let suffix := Name.mkSimple s!"step_{base.getNat + (i + 1) * 8192}"
    let step ← savedDecl mod.getString.toName area.getString.toName suffix
    proof := mkApp step proof
  let goal ← getMainGoal
  goal.assign proof
  replaceMainGoal []

local elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  match ← goal.getType with
  | .app (.app (.app (.const ``Eq us) α) _) rhs =>
    goal.assign (mkApp2 (mkConst ``Eq.refl us) α rhs)
    replaceMainGoal []
  | _ => throwError "expected an equality"

private theorem tests_eq : allowedByResidues = allowed := funext allowedByResidues_eq

private theorem lowerAnchor : Checked allowedByResidues 8577024 2380795979661 := by
  have prior : Checked allowedByResidues 8388608 2280311678414 := by
    rw [tests_eq]
    exact BitSieve.Certified.Eight.checked_endpoint
  reuse_steps "CertificadoDezesseis" "OMA.S_mo_212985.BitSieve.Certified.Sixteen" 8388608 23 prior

private theorem upperAnchor : Checked allowedByResidues 34054144 34456128081375 := by
  have prior : Checked allowedByResidues 16777216 8729068693022 := by
    rw [tests_eq]
    exact BitSieve.Certified.Sixteen.checked_endpoint
  have region := (trillion_saved region_33816576) (part2 (part1 prior))
  reuse_steps "CemTrilhoesParte3" "OMA.S_mo_212985.BitSieve.Certified.HundredTrillion" 33816576 29 region

private def lowerGaps : ℕ :=
  0xc0e0f0684442130781c0a0f058642e050784c0a170d8040605038146a0f0285c1a270080c0a110083c02092f8040611028a40e030584422110980c0a0b0082c2e030080c32051a85c6a05028141609008740a030680c160d0a85c1a2904804825307834220b0d80412010781c2a010a8dc0623038243a190484416050382c22230782c02050a8640a03058044e05148040a290e85c06050981436010e82c16050481c12010b85c06110b84c0631198741a17018040a15028343a1b0081412470380c02050481c06010883c0a190d87c2e030288c0e0b088240203208340617098243a0b0381412050b82c5e010481c0a0f06824560303824021b0686c22070187c1e07028bc2a0d028143a090380c22010283c3a110588c02050a834120d028240e0510804220f0c80c02090380c0e1d01834120b0581c220f1582432030584c160b018641e0701804120704894220308804463305804460903814123107844260b018440a010d8140a070b84452090085c16090380c5e0d0886c16050587c16170582c0a3b0586c02110482c5e170382c52030587c0a050488c6209038240a070885c0601018342a4304804121f0285c1603008240e031782c0e030881c1225018441601078341e0b0f84422031a88c1a030581c2a131084c16030291c0a050281c42071084c0601058240a010b8441205058043607028b4021b03824161102874220b0682402030680c16310289c02050283c0e030c8143607178241a2d028ac12050383c0a0d0e80c0e29078140a0b0386c3a0d0784c2e04

private def upperGaps : ℕ :=
  0x1981c46090282c1605188540a2b0285c22090b81c161b0380c1a03088740e052982c2a050080c1a0b048341e0702814160b0882c4e17118643601048943a0f158540223058243e05018ec0211029441a090b8140a2f0286436010583c2e3d0280c1a031485c02092185c0a031183436110584456150388c2e0f0284c0a090581c160b0d8441631048141607058540a01058a412050388402031d84c1201148540a2b048dc6a090881432050481c161d0190c160f0082c12110c8241a2f13844260f0388c0a1b0880452030087416150289406010b82402170280c2e0b0091c1e071981c121f0a80406011d85c0605068540e210083c1a0f0581426050783436130e8240a010b884621708824220d0481c2e030682c36190182c3a190184452131c81c061d068240a11118741a050a87c12110986c2e01078941e2b058240e0f028044e050281c2a23058a426050a8043631118240215028044e110b8041e01078143a02

private theorem checkedLower : Checked allowedByResidues 8585108 2385146568714 := by
  have eqBits : gapMask 507 lowerGaps =
      gapPrimeSlice (sixteen_saved macro_8388608) 188416 8084 := by kernel_rfl
  exact extend_gap_segment (a := 8388608) (offset := 188416) (k := 8084)
    (n := 507) (packed := lowerGaps) (sixteen_saved rows_262144_ok)
    (by decide) (by decide) (by decide) (sixteen_saved macro_8388608_ok)
    (by decide) lowerAnchor eqBits (gapSpan_le_of_mask eqBits) (by kernel_rfl)

private theorem checkedLowerBefore : Checked allowedByResidues 8585107 2385146568714 := by
  have eqBits : gapMask 507 lowerGaps =
      gapPrimeSlice (sixteen_saved macro_8388608) 188416 8083 := by kernel_rfl
  exact extend_gap_segment (a := 8388608) (offset := 188416) (k := 8083)
    (n := 507) (packed := lowerGaps) (sixteen_saved rows_262144_ok)
    (by decide) (by decide) (by decide) (sixteen_saved macro_8388608_ok)
    (by decide) lowerAnchor eqBits (gapSpan_le_of_mask eqBits) (by kernel_rfl)

private theorem checkedUpper : Checked allowedByResidues 34059983 34466890104765 := by
  have eqBits : gapMask 316 upperGaps =
      gapPrimeSlice (trillion_saved mask_33816576) 237568 5839 := by kernel_rfl
  exact extend_gap_segment (a := 33816576) (offset := 237568) (k := 5839)
    (n := 316) (packed := upperGaps) rows_ok (by decide) (by decide) (by decide)
    (trillion_saved mask_33816576_ok) (by decide) upperAnchor eqBits
    (gapSpan_le_of_mask eqBits) (by kernel_rfl)

theorem terminal_prime : (34059983 : ℕ).Prime :=
  (mask_segment_prime_iff (a := 33816576) (offset := 0) (k := 262144) (i := 243406)
    rows_ok (by decide) (by decide) (by decide) (trillion_saved mask_33816576_ok)
    (by decide) (by decide)).mp (by kernel_rfl)

theorem terminal_sum : primes 34059983 = 34466890104765 := checkedUpper.1.symm

theorem lower_sum : primes 8585108 = 2385146568714 := checkedLower.1.symm

theorem lower_sum_before : primes 8585107 = 2385146568714 := checkedLowerBefore.1.symm

private theorem total_value (n m : ℕ) (hm : n*(n+1) = 2*m) : total n = m := by
  have hn : (n : ℤ)*((n : ℤ)+1) = 2*(m : ℤ) := by exact_mod_cast hm
  have hs := twice_total n
  omega

private theorem total_lower_before : total 8585107 = 36852035393278 :=
  total_value 8585107 36852035393278 (by decide)

private theorem total_lower : total 8585108 = 36852043978386 :=
  total_value 8585108 36852043978386 (by decide)

private theorem total_triangle_before : total 8302636 = 34466886425566 :=
  total_value 8302636 34466886425566 (by decide)

private theorem total_triangle : total 8302637 = 34466894728203 :=
  total_value 8302637 34466894728203 (by decide)

theorem lower_nonprime_sum_before : others 8585107 = 34466888824564 := by
  have h := partition 8585107
  rw [lower_sum_before,total_lower_before] at h
  omega

theorem lower_nonprime_sum : others 8585108 = 34466897409672 := by
  have h := partition 8585108
  rw [lower_sum,total_lower] at h
  omega

theorem terminal_brackets :
    total 8302636 < primes 34059983 ∧ primes 34059983 < total 8302637 ∧
    others 8585107 < primes 34059983 ∧ primes 34059983 < others 8585108 := by
  rw [terminal_sum,total_triangle_before,total_triangle,lower_nonprime_sum_before,lower_nonprime_sum]
  decide

private theorem bracket_index {s : ℕ → ℤ} (mono : Monotone s) {y : ℤ} {n : ℕ}
    (found : ∃ k, y ≤ s k) (below : s n < y) (above : y ≤ s (n+1)) :
    Nat.find found = n+1 := by
  have a := Nat.find_min' found above
  have b := Nat.find_spec found
  by_contra! ne
  have c := mono (show Nat.find found ≤ n by omega)
  omega

theorem lower_cutoff : endpoint (primes 34059983) = 8585108 := by
  unfold endpoint
  exact bracket_index (remainder_saved other_mono) _ terminal_brackets.2.2.1
    (le_of_lt terminal_brackets.2.2.2)

theorem triangular_cutoff : triangleEnd (primes 34059983) = 8302637 := by
  unfold triangleEnd
  exact bracket_index (remainder_saved total_mono) _ terminal_brackets.1
    (le_of_lt terminal_brackets.2.1)

/-- Polynomial used to filter the gap between the two lower endpoints. -/
def gapPolynomial (y u : ℤ) (h : ℕ) : ℤ :=
  (h : ℤ)^4 - (8*y+4*u+1)*(h : ℤ)^2 + 4*u^2

theorem scaled_polynomial :
    gapPolynomial (primes 34059983) (primes 8585108) 462644 =
      (462644 : ℤ)^2 * (-(5247984 : ℤ) * 34059983) := by
  rw [terminal_sum,lower_sum]
  norm_num [gapPolynomial]

/-- The real prefix data pass the divisor and parity conditions and the
first power of the terminal prime while missing both exact equalities. -/
theorem false_survivor :
    (34059983 : ℕ).Prime ∧
    endpoint (primes 34059983) = 8585108 ∧
    triangleEnd (primes 34059983) = 8302637 ∧
    (0 : ℕ) < 462644 ∧
    (2 : ℤ) * primes 8585108 ≤ 462644 * (2 * 8585108 + 1) ∧
    (462644 : ℤ) * (8585108 + 1) ≤ 2 * primes 8585108 ∧
    (462644 : ℤ) * 10310937 = 2 * primes 8585108 ∧
    Even (462644 : ℕ) ∧ Odd (10310937 : ℕ) ∧
    (34059983 : ℤ) ∣ gapPolynomial (primes 34059983) (primes 8585108) 462644 ∧
    ¬ (34059983 : ℤ)^2 ∣ gapPolynomial (primes 34059983) (primes 8585108) 462644 := by
  refine ⟨terminal_prime,lower_cutoff,triangular_cutoff,?_⟩
  rw [scaled_polynomial,lower_sum]
  decide

theorem exact_excesses :
    total (triangleEnd (primes 34059983)) - primes 34059983 = 4623438 ∧
    others (endpoint (primes 34059983)) - primes 34059983 = 7304907 := by
  rw [triangular_cutoff,lower_cutoff]
  change total (8302637 : ℤ) - primes 34059983 = 4623438 ∧
    others (8585108 : ℤ) - primes 34059983 = 7304907
  rw [terminal_sum,total_triangle,lower_nonprime_sum]
  decide

#print axioms false_survivor
#print axioms exact_excesses

end OMA.S_mo_212985.TerminalGap
