import NonprimeWindowTest

namespace OMA.S_mo_212985.NonprimeWindow

open Progress

private theorem nonprime_mono : Monotone others := by
  intro x y xy
  unfold others
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n mem
    obtain ⟨interval, np⟩ := Finset.mem_filter.mp mem
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp interval).1, (Finset.mem_Icc.mp interval).2.trans xy⟩, np⟩
  · intro n mem _
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp mem).1).1
    omega

private theorem triangle_strict : StrictMono (fun n : ℕ => total (n : ℤ)) := by
  intro a b order
  have pos : 0 < ((b : ℤ) - a) * ((b : ℤ) + a + 1) := mul_pos (by omega) (by positivity)
  nlinarith only [pos, twice_total a, twice_total b]

private theorem index_le_cut {j a : ℕ} (hit : others (a : ℤ) = total (j : ℤ)) : j ≤ a := by
  by_contra! lt
  have strict := triangle_strict lt
  have below : others (a : ℤ) ≤ total (a : ℤ) := by
    unfold others total
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro n mem _
    have := (Finset.mem_Icc.mp mem).1
    omega
  linarith

/-- A two-sided window using the rank tests, without tests at any nearby prime. -/
theorem no_hits_in_window_with {b t down up : ℕ} {viable : ℕ → Bool} (base : 4 ≤ b)
    (bottom : 4 ≤ t - down) (left : down ≤ t) (np : ¬ b.Prime)
    (anchor : others (b : ℤ) = total (t : ℤ)) (skipped : total (t : ℤ) ∉ primeSums)
    (upSmall : up*(up+1) < b) (downSmall : down*(down+1) < b)
    (upperTest : ∀ j : ℕ, t-down < j → j < t+up → total (j : ℤ) ∈ primeSums → viable j = true)
    (upClear : ∀ s : ℕ, 0 < s → s < up → (possibleUp b t s && viable (t+s)) = false)
    (downClear : ∀ s : ℕ, 0 < s → s < down → (possibleDown b t s && viable (t-s)) = false)
    {x : ℤ} (low : total ((t-down : ℕ) : ℤ) < x) (high : x < total ((t+up : ℕ) : ℤ)) :
    x ∉ integerSums ∩ nonprimeSums ∩ primeSums := by
  rintro ⟨⟨⟨jz, jt⟩, ⟨az, nonprime, ac⟩⟩, prime⟩
  change total jz = x at jt
  change x = others az at ac
  have zero : total (0 : ℤ) = 0 := by decide
  have nonneg := triangle_strict.monotone (show 0 ≤ t-down from Nat.zero_le _)
  have positive : 0 < x := by
    change total (0:ℤ) ≤ total ((t-down : ℕ):ℤ) at nonneg
    omega
  have jj : (jz.toNat : ℤ) = jz := by
    apply Int.toNat_of_nonneg
    by_contra! neg
    have z : total jz = 0 := by simp [total, Finset.Icc_eq_empty_of_lt (show jz < 1 by omega)]
    omega
  have aa : (az.toNat : ℤ) = az := by
    apply Int.toNat_of_nonneg
    by_contra! neg
    have z : others az = 0 := by simp [others, Finset.Icc_eq_empty_of_lt (show az < 1 by omega)]
    omega
  let j := jz.toNat
  let a := az.toNat
  have jVal : total (j : ℤ) = x := by simpa only [j, jj] using jt
  have cut : others (a : ℤ) = total (j : ℤ) := by simpa only [a,j,aa,jj,jt] using ac.symm
  have amin := index_le_cut cut
  have jlo : t-down < j := by
    by_contra! small
    have := triangle_strict.monotone small
    change total (j:ℤ) ≤ total ((t-down : ℕ):ℤ) at this
    omega
  have jhi : j < t+up := by
    by_contra! big
    have := triangle_strict.monotone big
    change total ((t+up : ℕ):ℤ) ≤ total (j:ℤ) at this
    omega
  have alive := upperTest j jlo jhi (by simpa only [jVal] using prime)
  rcases lt_trichotomy t j with more | eq | less
  · let s := j-t
    have js : t+s = j := by dsimp [s]; omega
    have positiveS : 0 < s := by dsimp [s]; omega
    have within : s < up := by omega
    have small : s*(s+1)<b := (Nat.mul_le_mul within.le (by omega)).trans_lt upSmall
    have ordered : b ≤ a := by
      by_contra! contrary
      have cm := nonprime_mono (show (a:ℤ) ≤ b by exact_mod_cast contrary.le)
      have tm := triangle_strict more
      change total (t:ℤ) < total (j:ℤ) at tm
      omega
    have yes := possibleUp_of_hits (s := s) base ordered nonprime
      (index_le_cut anchor) small anchor (by simpa only [js] using cut)
    simpa only [yes, js, alive, Bool.and_self, Bool.true_eq_false] using upClear s positiveS within
  · exact skipped (by simpa only [eq, jVal] using prime)
  · let s := t-j
    have js : t-s = j := by dsimp [s]; omega
    have positiveS : 0 < s := by dsimp [s]; omega
    have within : s < down := by dsimp [s]; omega
    have small : s*(s+1)<b := (Nat.mul_le_mul within.le (by omega)).trans_lt downSmall
    have ordered : a ≤ b := by
      by_contra! contrary
      have cm := nonprime_mono (show (b:ℤ) ≤ a by exact_mod_cast contrary.le)
      have tm := triangle_strict less
      change total (j:ℤ) < total (t:ℤ) at tm
      omega
    have yes := possibleDown_of_hits (s := s) (by omega : 4 ≤ a) ordered np
      (by simpa only [js] using amin) (by dsimp [s]; omega) small
      (by simpa only [js] using cut) anchor
    simpa only [yes, js, alive, Bool.and_self, Bool.true_eq_false] using downClear s positiveS within

theorem no_hits_in_window {b t down up : ℕ} (base : 4 ≤ b)
    (bottom : 4 ≤ t - down) (left : down ≤ t) (np : ¬ b.Prime)
    (anchor : others (b : ℤ) = total (t : ℤ)) (skipped : total (t : ℤ) ∉ primeSums)
    (upSmall : up*(up+1) < b) (downSmall : down*(down+1) < b)
    (upClear : ∀ s : ℕ, 0 < s → s < up → possibleUp b t s = false)
    (downClear : ∀ s : ℕ, 0 < s → s < down → possibleDown b t s = false)
    {x : ℤ} (low : total ((t-down : ℕ) : ℤ) < x) (high : x < total ((t+up : ℕ) : ℤ)) :
    x ∉ integerSums ∩ nonprimeSums ∩ primeSums :=
  no_hits_in_window_with (viable := fun _ => true) base bottom left np anchor skipped
    upSmall downSmall (by intros; rfl) (by simpa using upClear) (by simpa using downClear) low high

def clearBefore (possible : ℕ → Bool) (bound : ℕ) : Bool :=
  (List.range (bound-1)).all fun i => !(possible (i+1))

theorem clearBefore_sound {f : ℕ → Bool} {n : ℕ} (proof : clearBefore f n = true)
    (s : ℕ) (pos : 0 < s) (lt : s < n) : f s = false := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have mem : i ∈ List.range (n-1) := List.mem_range.mpr (by omega)
  have result := List.all_eq_true.mp proof i mem
  simpa using result

#print axioms no_hits_in_window

end OMA.S_mo_212985.NonprimeWindow
