import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

namespace OMA.S_mo_212985.TerminalParity

open scoped BigOperators

private abbrev Triple := Σ _ : ℕ, Σ _ : ℕ, ℕ

private def original (n cap : ℕ) : Finset Triple :=
  (Finset.Icc 1 cap).sigma (fun a => (Finset.Ioc a (n / a)).sigma (fun b => (a.gcd b).divisors))

private def divided (n cap : ℕ) : Finset Triple :=
  (Finset.Icc 1 cap).sigma (fun d => (Finset.Icc 1 (cap / d)).sigma
    (fun k => Finset.Ioc k (n / (d * d) / k)))

private def divide (x : Triple) : Triple :=
  ⟨x.2.2, ⟨x.1 / x.2.2, x.2.1 / x.2.2⟩⟩

private def multiply (x : Triple) : Triple :=
  ⟨x.1 * x.2.1, ⟨x.1 * x.2.2, x.1⟩⟩

private theorem divide_mem {n cap : ℕ} {x : Triple} (hx : x ∈ original n cap) :
    divide x ∈ divided n cap := by
  rcases x with ⟨a, b, d⟩
  simp only [original, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc, Nat.mem_divisors] at hx
  obtain ⟨⟨ha₀, ha⟩, ⟨hab, hb⟩, hd, _⟩ := hx
  have da := hd.trans (Nat.gcd_dvd_left a b)
  have db := hd.trans (Nat.gcd_dvd_right a b)
  have hda := Nat.div_mul_cancel da
  have hdb := Nat.div_mul_cancel db
  have hd₀ : 0 < d := Nat.pos_of_dvd_of_pos da ha₀
  have hk : 0 < a / d := Nat.pos_of_mul_pos_right (by rwa [hda])
  have hkl : a / d < b / d := by
    apply (Nat.mul_lt_mul_right hd₀).mp
    rwa [hda, hdb]
  have habn : b * a ≤ n := (Nat.le_div_iff_mul_le ha₀).mp hb
  have hquot : b / d ≤ n / (d * d) / (a / d) := by
    rw [Nat.le_div_iff_mul_le hk, Nat.le_div_iff_mul_le (Nat.mul_pos hd₀ hd₀)]
    calc
      b / d * (a / d) * (d * d) = (b / d * d) * (a / d * d) := by ring
      _ = b * a := by rw [hdb, hda]
      _ ≤ n := habn
  simp only [divide, divided, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc]
  exact ⟨⟨hd₀, (Nat.le_of_dvd ha₀ da).trans ha⟩,
    ⟨hk, (Nat.le_div_iff_mul_le hd₀).mpr (by rwa [hda])⟩, hkl, hquot⟩

private theorem multiply_mem {n cap : ℕ} {x : Triple} (hx : x ∈ divided n cap) :
    multiply x ∈ original n cap := by
  rcases x with ⟨d, k, j⟩
  simp only [divided, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc] at hx
  obtain ⟨⟨hd, _⟩, ⟨hk, hcap⟩, hkj, hj⟩ := hx
  have ha : 0 < d * k := Nat.mul_pos hd hk
  have hkle : k * d ≤ cap := (Nat.le_div_iff_mul_le hd).mp hcap
  have hmul : j * k * (d * d) ≤ n :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos hd hd)).mp ((Nat.le_div_iff_mul_le hk).mp hj)
  have hb : d * j ≤ n / (d * k) := by
    apply (Nat.le_div_iff_mul_le ha).mpr
    calc
      d * j * (d * k) = j * k * (d * d) := by ring
      _ ≤ n := hmul
  have hgc : (d * k).gcd (d * j) ≠ 0 := (Nat.gcd_pos_of_pos_left _ ha).ne'
  simp only [multiply, original, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc, Nat.mem_divisors]
  exact ⟨⟨ha, by simpa only [Nat.mul_comm] using hkle⟩, ⟨Nat.mul_lt_mul_of_pos_left hkj hd, hb⟩,
    Nat.dvd_gcd (dvd_mul_right d k) (dvd_mul_right d j), hgc⟩

private theorem multiply_divide {n cap : ℕ} {x : Triple} (hx : x ∈ original n cap) :
    multiply (divide x) = x := by
  rcases x with ⟨a, b, d⟩
  have hd := (Nat.mem_divisors.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx).2).2).1
  have ha := Nat.div_mul_cancel (hd.trans (Nat.gcd_dvd_left a b))
  have hb := Nat.div_mul_cancel (hd.trans (Nat.gcd_dvd_right a b))
  simp [multiply, divide, Nat.mul_comm d, ha, hb]

private theorem divide_multiply {n cap : ℕ} {x : Triple} (hx : x ∈ divided n cap) :
    divide (multiply x) = x := by
  rcases x with ⟨d, k, j⟩
  have hd : 0 < d := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hx).1).1
  simp [divide, multiply, Nat.mul_div_cancel_left _ hd]

/-- Reindex weighted common divisors of increasing factor pairs by the divisor
and the two scaled factors. The first factor is bounded by `cap`. -/
theorem sum_divisor_pairs {R : Type*} [AddCommMonoid R] (n cap : ℕ) (f : ℕ → R) :
    (∑ a ∈ Finset.Icc 1 cap, ∑ b ∈ Finset.Ioc a (n / a), ∑ d ∈ (a.gcd b).divisors, f d) =
    ∑ d ∈ Finset.Icc 1 cap, ∑ k ∈ Finset.Icc 1 (cap / d), (n / (d * d) / k - k) • f d := by
  have changeIndex : (∑ x ∈ original n cap, f x.2.2) = ∑ x ∈ divided n cap, f x.1 := by
    refine Finset.sum_bij' (fun x _ => divide x) (fun x _ => multiply x)
      (fun _ hx => divide_mem hx) (fun _ hx => multiply_mem hx)
      (fun _ hx => multiply_divide hx) (fun _ hx => divide_multiply hx) (fun _ _ => rfl)
  simp only [original, divided, Finset.sum_sigma] at changeIndex
  simpa only [Finset.sum_const, Nat.card_Ioc] using changeIndex

end OMA.S_mo_212985.TerminalParity

#print axioms OMA.S_mo_212985.TerminalParity.sum_divisor_pairs
