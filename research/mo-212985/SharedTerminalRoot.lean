import BaseDaProva
import Mathlib.Data.ZMod.Basic

namespace OMA.S_mo_212985.SharedTerminalRoot

open Progress

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- For a triangular target the prescribed coordinates already give a common root. -/
theorem same_root_at_triangular_target {t : ℕ} {y p b d e a c : ℤ}
    (triangular : total (t : ℤ) = y)
    (first : 8 * (y - p) + 1 = d * a ^ 2) (second : 8 * (y - b) + 1 = e * c ^ 2) :
    ∃ x : ℤ, x ^ 2 - d * a ^ 2 = 8 * p ∧ x ^ 2 - e * c ^ 2 = 8 * b := by
  have triangle := twice_total t
  rw [triangular] at triangle
  refine ⟨2 * (t : ℤ) + 1, ?_, ?_⟩ <;> nlinarith

/-- The first lower prefix at or above the prime prefix through 401 is at 188. -/
theorem prefix_data :
    (401 : ℕ).Prime ∧ ¬(188 : ℕ).Prime ∧ primes 401 = 14288 ∧
      others 187 = 14131 ∧ others 188 = 14319 := by
  decide +kernel

/-- Both coefficients use the same target, the prime prefix through 401. -/
theorem preceding_discriminants :
    8 * (primes 401 - 401) + 1 = 111097 ∧
    8 * (primes 401 - 188) + 1 = 112801 := by
  rw [prefix_data.2.2.1]
  decide

theorem separate_integral_solutions :
    (∃ x u : ℤ, x ^ 2 - 111097 * u ^ 2 = 8 * 401) ∧
    (∃ x v : ℤ, x ^ 2 - 112801 * v ^ 2 = 8 * 188) := by
  constructor
  · exact ⟨170593497281, 511812993, by decide⟩
  · exact ⟨4717168866699931336140888709681276934274767526085607923560251027807868670462311971487496881051848193358626612344260427582620997755427391277797625578892411169296662665, 14045103653282180504695431710036248159250564946027229692902366765230455817062052305834273086832069045900369487622386903171523504234148729854974022725321342303513161, by decide⟩

/-- If the jump is 2 mod 3 and the coefficient is 1 mod 3, its square term vanishes mod 9. -/
private theorem term_vanishes :
    ∀ d p x u : ZMod 9, d.val % 3 = 1 → p.val % 3 = 2 →
      x ^ 2 - d * u ^ 2 = 8 * p → d * u ^ 2 = 0 := by
  decide +kernel

/-- With these residue classes, any shared root forces congruent terminal steps mod 9. -/
theorem equal_steps_mod_nine {d e p b x u v : ZMod 9}
    (hd : d.val % 3 = 1) (he : e.val % 3 = 1)
    (hp : p.val % 3 = 2) (hb : b.val % 3 = 2)
    (first : x ^ 2 - d * u ^ 2 = 8 * p) (second : x ^ 2 - e * v ^ 2 = 8 * b) : p = b := by
  rw [term_vanishes d p x u hd hp first, sub_zero] at first
  rw [term_vanishes e b x v he hb second, sub_zero] at second
  have neg : (8 : ZMod 9) = -1 := by decide
  simpa [neg] using first.symm.trans second

theorem no_shared_integral_root (x u v : ℤ) :
    ¬(x ^ 2 - 111097 * u ^ 2 = 8 * 401 ∧
      x ^ 2 - 112801 * v ^ 2 = 8 * 188) := by
  rintro ⟨first, second⟩
  have h1 := congrArg (fun z : ℤ => (z : ZMod 9)) first
  have h2 := congrArg (fun z : ℤ => (z : ZMod 9)) second
  push_cast at h1 h2
  have impossible := equal_steps_mod_nine (d := 111097) (e := 112801) (p := 401) (b := 188)
    (x := x) (u := u) (v := v) (by decide) (by decide) (by decide) (by decide) h1 h2
  exact (by decide : (401 : ZMod 9) ≠ 188) impossible

#print axioms same_root_at_triangular_target
#print axioms prefix_data
#print axioms preceding_discriminants
#print axioms separate_integral_solutions
#print axioms equal_steps_mod_nine
#print axioms no_shared_integral_root

end OMA.S_mo_212985.SharedTerminalRoot
