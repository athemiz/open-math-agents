import PrefixosPorLacunas
import Mathlib.Tactic

namespace OMA.S_mo_212985.LowerFactors

open Progress BitSieve

/-- Twice the difference of triangular numbers at b and b-h. -/
def height (b h : ℕ) : ℕ := h*(2*b+1-h)

private theorem height_increases {b u v : ℕ} (uv : u<v) (vb : v≤b) :
    height b u < height b v := by
  unfold height
  have eu : 2*b+1-u+u=2*b+1 := by omega
  have ev : 2*b+1-v+v=2*b+1 := by omega
  have pos := Nat.mul_pos (by omega : 0<v-u) (by omega : 0<2*b+1-u-v)
  zify at eu ev pos ⊢
  push_cast [Nat.cast_sub (show u≤v by omega), Nat.cast_sub (show v≤2*b+1-u by omega),
    Nat.cast_sub (show u≤2*b+1 by omega), Nat.cast_sub (show v≤2*b+1 by omega)] at *
  nlinarith

private theorem height_mono_b {a b : ℕ} (ab : a≤b) (h : ℕ) :
    height a h ≤ height b h :=
  Nat.mul_le_mul_left _ (by omega)

def noCut (a w n h : ℕ) : Bool :=
  let twice := h+n/h
  decide (n%h ≠ 0 ∨ twice%2 ≠ 1 ∨ twice < 2*(a+1)+1 ∨ 2*(a+w)+1 < twice)

def checkCandidates (a w n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | h, k+1 => noCut a w n h && checkCandidates a w n (h+1) k

private theorem candidates_sound {a w n h k j : ℕ}
    (ok : checkCandidates a w n h k = true) (lo : h≤j) (hi : j<h+k) :
    noCut a w n j = true := by
  induction k generalizing h with
  | zero => omega
  | succ k ih =>
    change (_ && _) = true at ok
    have both := Bool.and_eq_true_iff.mp ok
    by_cases eq : h=j
    · simpa [eq] using both.1
    · exact ih both.2 (by omega) (by omega)

/-- The two packed integers propose the first possible small factor and the
number of candidates. The inequalities independently certify this range. -/
def band (a w s h k : ℕ) : Bool :=
  if w=0 then true else
  decide (0<h ∧ h+k≤a+1 ∧ height (a+w) (h-1)<2*s ∧ 2*s<height (a+1) (h+k))
    && checkCandidates a w (2*s) h k

theorem band_sound {a w s h k b j : ℕ} (ok : band a w s h k = true)
    (lo : a<b) (hi : b≤a+w) (within : j≤b) : height b j ≠ 2*s := by
  have wpos : w≠0 := by omega
  simp only [band, if_neg wpos, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨hp, hb, lower, upper⟩, checked⟩ := ok
  intro eq
  have jlo : h≤j := by
    by_contra! wrong
    have monotone : height (a+w) j ≤ height (a+w) (h-1) := by
      rcases lt_or_eq_of_le (by omega : j≤h-1) with lt | same
      · exact (height_increases lt (by omega)).le
      · rw [same]
    have := height_mono_b hi j
    omega
  have jhi : j<h+k := by
    by_contra! wrong
    have monotone : height b (h+k) ≤ height b j := by
      rcases lt_or_eq_of_le wrong with lt | same
      · exact (height_increases lt within).le
      · rw [same]
    have := height_mono_b (by omega : a+1≤b) (h+k)
    omega
  have no := candidates_sound checked jlo jhi
  have jp : 0<j := by omega
  have ed : 2*s / j = 2*b+1-j := by
    rw [← eq, height, Nat.mul_div_cancel_left _ jp]
  have em : 2*s % j = 0 := by rw [← eq, height, Nat.mul_mod_right]
  have es : j + 2*s/j = 2*b+1 := by omega
  simp only [noCut, decide_eq_true_eq] at no
  omega

#print axioms band_sound

end OMA.S_mo_212985.LowerFactors
