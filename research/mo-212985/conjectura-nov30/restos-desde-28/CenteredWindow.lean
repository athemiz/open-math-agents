import Mathlib.Tactic

namespace MO212985.CenteredWindow

def form (n a b : ℤ) : ℤ :=
  a ^ 2 + b ^ 2 - n * a * b

/-- A Vieta move changes one root of the quadratic or swaps the coordinates. -/
inductive VietaStep (n : ℤ) : ℤ × ℤ → ℤ × ℤ → Prop
  | swap (a b : ℤ) : VietaStep n (a, b) (b, a)
  | otherRoot (a b : ℤ) : VietaStep n (a, b) (a, n * a - b)

theorem form_swap (n a b : ℤ) : form n b a = form n a b := by
  unfold form
  ring

theorem form_otherRoot (n a b : ℤ) : form n a (n * a - b) = form n a b := by
  unfold form
  ring

theorem vieta_step_symmetric {n : ℤ} {first second : ℤ × ℤ}
    (hstep : VietaStep n first second) : VietaStep n second first := by
  cases hstep with
  | swap a b => exact .swap b a
  | otherRoot a b =>
    have hback : n * a - (n * a - b) = b := by ring
    simpa only [hback] using VietaStep.otherRoot (n := n) a (n * a - b)

private theorem odd_root_sum {n a b : ℤ} (hn : Even n) (hop : Odd (a + b)) :
    Odd (a + (n * a - b)) := by
  obtain ⟨r, hr⟩ := hn
  obtain ⟨s, hs⟩ := hop
  refine ⟨s + r * a - b, ?_⟩
  linear_combination a * hr + hs

private theorem ordered_seed {n Q : ℤ} (hn : Even n) (hQ : Q < 0) (M : ℕ) :
    ∀ a b : ℤ, a.toNat = M → 0 < a → a ≤ b → Odd (a + b) → form n a b = Q →
      ∃ x y : ℤ, 1 ≤ x ∧ x < y ∧ 2 * y ≤ n * x ∧ Odd (x + y) ∧ form n x y = Q ∧
        Relation.ReflTransGen (VietaStep n) (a, b) (x, y) := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro a b hMeasure ha hab hop hForm
    have hb : 0 < b := ha.trans_le hab
    have hab' : a < b := by
      obtain ⟨v, hv⟩ := hop
      omega
    by_cases hReduced : 2 * b ≤ n * a
    · exact ⟨a, b, by omega, hab', hReduced, hop, hForm, .refl⟩
    · let c := n * a - b
      have hc : 0 < c := by
        by_contra! hc₀
        have hprod := mul_le_mul_of_nonneg_right (show n * a ≤ b by
          simpa [c, sub_nonpos] using hc₀) hb.le
        have hNonneg : 0 ≤ form n a b := by
          unfold form
          nlinarith only [hprod, sq_nonneg a]
        omega
      have hcForm : form n a c = Q := (form_otherRoot n a b).trans hForm
      have hcOdd : Odd (a + c) := odd_root_sum hn hop
      have hFirst : Relation.ReflTransGen (VietaStep n) (a, b) (a, c) :=
        .single (.otherRoot a b)
      by_cases hac : a ≤ c
      · have hac' : a < c := by
          obtain ⟨v, hv⟩ := hcOdd
          omega
        have hReduced' : 2 * c ≤ n * a := by
          dsimp [c]
          omega
        exact ⟨a, c, by omega, hac', hReduced', hcOdd, hcForm, hFirst⟩
      · have hSmall : c.toNat < M := by omega
        obtain ⟨x, y, hx, hxy, hxyBound, hParity, hEq, hPath⟩ :=
          ih c.toNat hSmall c a rfl hc (by omega)
            (by simpa only [add_comm] using hcOdd) ((form_swap n a c).trans hcForm)
        exact ⟨x, y, hx, hxy, hxyBound, hParity, hEq,
          (hFirst.tail (.swap a c)).trans hPath⟩

/-- A negative form value and opposite parities admit a reduced positive seed.
Each nonterminal descent step decreases the smaller coordinate. -/
theorem seed_reduction {n Q h J : ℤ}
    (hn : Even n) (hQ : Q < 0) (hh : 0 < h) (hJ : 0 < J)
    (hop : Odd (h + J)) (hForm : form n h J = Q) :
    ∃ a b : ℤ, 1 ≤ a ∧ a < b ∧ 2 * b ≤ n * a ∧ Odd (a + b) ∧ form n a b = Q ∧
      Relation.ReflTransGen (VietaStep n) (h, J) (a, b) := by
  by_cases hsort : h ≤ J
  · exact ordered_seed hn hQ h.toNat h J rfl hh hsort hop hForm
  · obtain ⟨a, b, ha, hab, hBound, hParity, hEq, hPath⟩ :=
      ordered_seed hn hQ J.toNat J h rfl hJ (by omega)
        (by simpa only [add_comm] using hop) ((form_swap n h J).trans hForm)
    exact ⟨a, b, ha, hab, hBound, hParity, hEq,
      (Relation.ReflTransGen.single (.swap h J)).trans hPath⟩

/-- The centered equation only allows three reduced seeds, with their displayed residues. -/
theorem classify_seed {k s a b : ℤ}
    (hk : 600 ≤ k) (hs : |s| ≤ k) (ha : 1 ≤ a) (hab : a < b)
    (hReduced : 2 * b ≤ (4 * k + 2) * a) (hop : Odd (a + b))
    (hForm : form (4 * k + 2) a b = 293 - 34 * (4 * k + 2) + 8 * s) :
    (a = 2 ∧ b = 17 ∧ s = 0) ∨
    (a = 1 ∧ b = 34 ∧ s = 108) ∨
    (a = 1 ∧ b = 36 ∧ s = 125 - k) := by
  obtain ⟨hs₀, hs₁⟩ := abs_le.mp hs
  have ha₀ : 0 ≤ a := by omega
  have hb₀ : 0 ≤ b := by omega
  have hA := mul_le_mul_of_nonneg_left hab.le ha₀
  have hB := mul_le_mul_of_nonneg_right hReduced hb₀
  have hProdBound : (4 * k) * (a * b) ≤ 72 * (4 * k + 2) - 594 := by
    unfold form at hForm
    nlinarith only [hForm, hA, hB, hs₀]
  have hProdSmall : a * b < 72 := by
    by_contra! hlarge
    have hbound := mul_le_mul_of_nonneg_left hlarge (show 0 ≤ 4 * k by omega)
    nlinarith only [hProdBound, hbound]
  obtain ⟨v, hv⟩ := hop
  have hEvenProd : (a * b) % 2 = 0 := by
    have hp : a % 2 = 0 ∨ b % 2 = 0 := by omega
    rcases hp with haEven | hbEven
    · rw [Int.mul_emod, haEven, zero_mul, Int.zero_emod]
    · rw [Int.mul_emod, hbEven, mul_zero, Int.zero_emod]
  have hbBound : b ≤ 70 := by
    have hp := mul_le_mul_of_nonneg_right ha hb₀
    omega
  have hDifference : (b - a) ^ 2 ≤ 4761 := by
    nlinarith only
      [mul_nonneg (show 0 ≤ 69 - (b - a) by omega) (show 0 ≤ 69 + (b - a) by omega)]
  have hCentered : 8 * s = 4 * k * (34 - a * b) + (b - a) ^ 2 - 225 := by
    unfold form at hForm
    linear_combination -hForm
  have hProdLo : 32 ≤ a * b := by
    by_contra! hlt
    have hbound := mul_le_mul_of_nonneg_left (show 4 ≤ 34 - a * b by omega)
      (show 0 ≤ 4 * k by omega)
    nlinarith only [hCentered, hbound, sq_nonneg (b - a), hk, hs₁]
  have hProdHi : a * b ≤ 36 := by
    by_contra! hgt
    have hbound := mul_le_mul_of_nonneg_left (show 34 - a * b ≤ -4 by omega)
      (show 0 ≤ 4 * k by omega)
    nlinarith only [hCentered, hbound, hDifference, hk, hs₀]
  have haSmall : a ≤ 5 := by
    by_contra! hlarge
    have h₁ := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ (7 : ℤ) by norm_num)
    have h₂ := mul_le_mul_of_nonneg_left (show 7 ≤ b by omega) ha₀
    omega
  have hPairs :
      (a = 1 ∧ b = 32) ∨ (a = 1 ∧ b = 34) ∨ (a = 1 ∧ b = 36) ∨
      (a = 2 ∧ b = 17) ∨ (a = 3 ∧ b = 12) ∨ (a = 4 ∧ b = 9) := by
    interval_cases a <;> omega
  rcases hPairs with h | h | h | h | h | h <;>
    obtain ⟨rfl, rfl⟩ := h <;> norm_num at hCentered <;> omega

/-- The centered residue is 0, 108, or 125 minus k in the entire k ≥ 600 window. -/
theorem centered_window {k s h J : ℤ}
    (hk : 600 ≤ k) (hs : |s| ≤ k) (hh : 0 < h) (hJ : 0 < J)
    (hop : (Even h ∧ Odd J) ∨ (Odd h ∧ Even J))
    (hForm : h ^ 2 + J ^ 2 - (4 * k + 2) * h * J = 293 - 34 * (4 * k + 2) + 8 * s) :
    s = 0 ∨ s = 108 ∨ s = 125 - k := by
  have hn : Even (4 * k + 2) := ⟨2 * k + 1, by ring⟩
  have hQ : 293 - 34 * (4 * k + 2) + 8 * s < 0 := by
    have hUpper := (abs_le.mp hs).2
    omega
  have hOdd : Odd (h + J) := by
    rcases hop with ⟨he, ho⟩ | ⟨ho, he⟩
    · exact he.add_odd ho
    · exact ho.add_even he
  obtain ⟨a, b, ha, hab, hReduced, hParity, hEq, _⟩ :=
    seed_reduction hn hQ hh hJ hOdd (show form (4 * k + 2) h J = _ from hForm)
  rcases classify_seed hk hs ha hab hReduced hParity hEq with ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩
  · exact Or.inl hs
  · exact Or.inr (Or.inl hs)
  · exact Or.inr (Or.inr hs)

end MO212985.CenteredWindow

#print axioms MO212985.CenteredWindow.vieta_step_symmetric
#print axioms MO212985.CenteredWindow.seed_reduction
#print axioms MO212985.CenteredWindow.classify_seed
#print axioms MO212985.CenteredWindow.centered_window
