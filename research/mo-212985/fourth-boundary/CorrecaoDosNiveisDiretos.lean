import QuartoNiveisDiretos

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace OMA.S_mo_212985.FourthSpecialized
open FourthRough


theorem sound0 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q0 base v = RoughRecursion.eval FourthRough.oracle list0 v := cert v

private theorem a1 : FourthRough.oracle 10 = 17 := by rough_kernel_refl
theorem sound1 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q1 base v = RoughRecursion.eval FourthRough.oracle list1 v := by
  change (if v < 121 then FourthRouted.oracle v else q0 base v - 11 * (q0 base (v/11) - 17)) =
    (if v < 121 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list0 v -
      11 * (RoughRecursion.eval FourthRough.oracle list0 (v/11) - FourthRough.oracle 10))
  rw [← sound0 cert v, ← sound0 cert (v/11), a1]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a2 : FourthRough.oracle 12 = 28 := by rough_kernel_refl
theorem sound2 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q2 base v = RoughRecursion.eval FourthRough.oracle list2 v := by
  change (if v < 169 then FourthRouted.oracle v else q1 base v - 13 * (q1 base (v/13) - 28)) =
    (if v < 169 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list1 v -
      13 * (RoughRecursion.eval FourthRough.oracle list1 (v/13) - FourthRough.oracle 12))
  rw [← sound1 cert v, ← sound1 cert (v/13), a2]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a3 : FourthRough.oracle 16 = 41 := by rough_kernel_refl
theorem sound3 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q3 base v = RoughRecursion.eval FourthRough.oracle list3 v := by
  change (if v < 289 then FourthRouted.oracle v else q2 base v - 17 * (q2 base (v/17) - 41)) =
    (if v < 289 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list2 v -
      17 * (RoughRecursion.eval FourthRough.oracle list2 (v/17) - FourthRough.oracle 16))
  rw [← sound2 cert v, ← sound2 cert (v/17), a3]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a4 : FourthRough.oracle 18 = 58 := by rough_kernel_refl
theorem sound4 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q4 base v = RoughRecursion.eval FourthRough.oracle list4 v := by
  change (if v < 361 then FourthRouted.oracle v else q3 base v - 19 * (q3 base (v/19) - 58)) =
    (if v < 361 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list3 v -
      19 * (RoughRecursion.eval FourthRough.oracle list3 (v/19) - FourthRough.oracle 18))
  rw [← sound3 cert v, ← sound3 cert (v/19), a4]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a5 : FourthRough.oracle 22 = 77 := by rough_kernel_refl
theorem sound5 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q5 base v = RoughRecursion.eval FourthRough.oracle list5 v := by
  change (if v < 529 then FourthRouted.oracle v else q4 base v - 23 * (q4 base (v/23) - 77)) =
    (if v < 529 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list4 v -
      23 * (RoughRecursion.eval FourthRough.oracle list4 (v/23) - FourthRough.oracle 22))
  rw [← sound4 cert v, ← sound4 cert (v/23), a5]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a6 : FourthRough.oracle 28 = 100 := by rough_kernel_refl
theorem sound6 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q6 base v = RoughRecursion.eval FourthRough.oracle list6 v := by
  change (if v < 841 then FourthRouted.oracle v else q5 base v - 29 * (q5 base (v/29) - 100)) =
    (if v < 841 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list5 v -
      29 * (RoughRecursion.eval FourthRough.oracle list5 (v/29) - FourthRough.oracle 28))
  rw [← sound5 cert v, ← sound5 cert (v/29), a6]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a7 : FourthRough.oracle 30 = 129 := by rough_kernel_refl
theorem sound7 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q7 base v = RoughRecursion.eval FourthRough.oracle list7 v := by
  change (if v < 961 then FourthRouted.oracle v else q6 base v - 31 * (q6 base (v/31) - 129)) =
    (if v < 961 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list6 v -
      31 * (RoughRecursion.eval FourthRough.oracle list6 (v/31) - FourthRough.oracle 30))
  rw [← sound6 cert v, ← sound6 cert (v/31), a7]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a8 : FourthRough.oracle 36 = 160 := by rough_kernel_refl
theorem sound8 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q8 base v = RoughRecursion.eval FourthRough.oracle list8 v := by
  change (if v < 1369 then FourthRouted.oracle v else q7 base v - 37 * (q7 base (v/37) - 160)) =
    (if v < 1369 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list7 v -
      37 * (RoughRecursion.eval FourthRough.oracle list7 (v/37) - FourthRough.oracle 36))
  rw [← sound7 cert v, ← sound7 cert (v/37), a8]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a9 : FourthRough.oracle 40 = 197 := by rough_kernel_refl
theorem sound9 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q9 base v = RoughRecursion.eval FourthRough.oracle list9 v := by
  change (if v < 1681 then FourthRouted.oracle v else q8 base v - 41 * (q8 base (v/41) - 197)) =
    (if v < 1681 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list8 v -
      41 * (RoughRecursion.eval FourthRough.oracle list8 (v/41) - FourthRough.oracle 40))
  rw [← sound8 cert v, ← sound8 cert (v/41), a9]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a10 : FourthRough.oracle 42 = 238 := by rough_kernel_refl
theorem sound10 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q10 base v = RoughRecursion.eval FourthRough.oracle list10 v := by
  change (if v < 1849 then FourthRouted.oracle v else q9 base v - 43 * (q9 base (v/43) - 238)) =
    (if v < 1849 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list9 v -
      43 * (RoughRecursion.eval FourthRough.oracle list9 (v/43) - FourthRough.oracle 42))
  rw [← sound9 cert v, ← sound9 cert (v/43), a10]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a11 : FourthRough.oracle 46 = 281 := by rough_kernel_refl
theorem sound11 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q11 base v = RoughRecursion.eval FourthRough.oracle list11 v := by
  change (if v < 2209 then FourthRouted.oracle v else q10 base v - 47 * (q10 base (v/47) - 281)) =
    (if v < 2209 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list10 v -
      47 * (RoughRecursion.eval FourthRough.oracle list10 (v/47) - FourthRough.oracle 46))
  rw [← sound10 cert v, ← sound10 cert (v/47), a11]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a12 : FourthRough.oracle 52 = 328 := by rough_kernel_refl
theorem sound12 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q12 base v = RoughRecursion.eval FourthRough.oracle list12 v := by
  change (if v < 2809 then FourthRouted.oracle v else q11 base v - 53 * (q11 base (v/53) - 328)) =
    (if v < 2809 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list11 v -
      53 * (RoughRecursion.eval FourthRough.oracle list11 (v/53) - FourthRough.oracle 52))
  rw [← sound11 cert v, ← sound11 cert (v/53), a12]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a13 : FourthRough.oracle 58 = 381 := by rough_kernel_refl
theorem sound13 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q13 base v = RoughRecursion.eval FourthRough.oracle list13 v := by
  change (if v < 3481 then FourthRouted.oracle v else q12 base v - 59 * (q12 base (v/59) - 381)) =
    (if v < 3481 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list12 v -
      59 * (RoughRecursion.eval FourthRough.oracle list12 (v/59) - FourthRough.oracle 58))
  rw [← sound12 cert v, ← sound12 cert (v/59), a13]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a14 : FourthRough.oracle 60 = 440 := by rough_kernel_refl
theorem sound14 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q14 base v = RoughRecursion.eval FourthRough.oracle list14 v := by
  change (if v < 3721 then FourthRouted.oracle v else q13 base v - 61 * (q13 base (v/61) - 440)) =
    (if v < 3721 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list13 v -
      61 * (RoughRecursion.eval FourthRough.oracle list13 (v/61) - FourthRough.oracle 60))
  rw [← sound13 cert v, ← sound13 cert (v/61), a14]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a15 : FourthRough.oracle 66 = 501 := by rough_kernel_refl
theorem sound15 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q15 base v = RoughRecursion.eval FourthRough.oracle list15 v := by
  change (if v < 4489 then FourthRouted.oracle v else q14 base v - 67 * (q14 base (v/67) - 501)) =
    (if v < 4489 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list14 v -
      67 * (RoughRecursion.eval FourthRough.oracle list14 (v/67) - FourthRough.oracle 66))
  rw [← sound14 cert v, ← sound14 cert (v/67), a15]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a16 : FourthRough.oracle 70 = 568 := by rough_kernel_refl
theorem sound16 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q16 base v = RoughRecursion.eval FourthRough.oracle list16 v := by
  change (if v < 5041 then FourthRouted.oracle v else q15 base v - 71 * (q15 base (v/71) - 568)) =
    (if v < 5041 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list15 v -
      71 * (RoughRecursion.eval FourthRough.oracle list15 (v/71) - FourthRough.oracle 70))
  rw [← sound15 cert v, ← sound15 cert (v/71), a16]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a17 : FourthRough.oracle 72 = 639 := by rough_kernel_refl
theorem sound17 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q17 base v = RoughRecursion.eval FourthRough.oracle list17 v := by
  change (if v < 5329 then FourthRouted.oracle v else q16 base v - 73 * (q16 base (v/73) - 639)) =
    (if v < 5329 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list16 v -
      73 * (RoughRecursion.eval FourthRough.oracle list16 (v/73) - FourthRough.oracle 72))
  rw [← sound16 cert v, ← sound16 cert (v/73), a17]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a18 : FourthRough.oracle 78 = 712 := by rough_kernel_refl
theorem sound18 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q18 base v = RoughRecursion.eval FourthRough.oracle list18 v := by
  change (if v < 6241 then FourthRouted.oracle v else q17 base v - 79 * (q17 base (v/79) - 712)) =
    (if v < 6241 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list17 v -
      79 * (RoughRecursion.eval FourthRough.oracle list17 (v/79) - FourthRough.oracle 78))
  rw [← sound17 cert v, ← sound17 cert (v/79), a18]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a19 : FourthRough.oracle 82 = 791 := by rough_kernel_refl
theorem sound19 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q19 base v = RoughRecursion.eval FourthRough.oracle list19 v := by
  change (if v < 6889 then FourthRouted.oracle v else q18 base v - 83 * (q18 base (v/83) - 791)) =
    (if v < 6889 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list18 v -
      83 * (RoughRecursion.eval FourthRough.oracle list18 (v/83) - FourthRough.oracle 82))
  rw [← sound18 cert v, ← sound18 cert (v/83), a19]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a20 : FourthRough.oracle 88 = 874 := by rough_kernel_refl
theorem sound20 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q20 base v = RoughRecursion.eval FourthRough.oracle list20 v := by
  change (if v < 7921 then FourthRouted.oracle v else q19 base v - 89 * (q19 base (v/89) - 874)) =
    (if v < 7921 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list19 v -
      89 * (RoughRecursion.eval FourthRough.oracle list19 (v/89) - FourthRough.oracle 88))
  rw [← sound19 cert v, ← sound19 cert (v/89), a20]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a21 : FourthRough.oracle 96 = 963 := by rough_kernel_refl
theorem sound21 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q21 base v = RoughRecursion.eval FourthRough.oracle list21 v := by
  change (if v < 9409 then FourthRouted.oracle v else q20 base v - 97 * (q20 base (v/97) - 963)) =
    (if v < 9409 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list20 v -
      97 * (RoughRecursion.eval FourthRough.oracle list20 (v/97) - FourthRough.oracle 96))
  rw [← sound20 cert v, ← sound20 cert (v/97), a21]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a22 : FourthRough.oracle 100 = 1060 := by rough_kernel_refl
theorem sound22 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q22 base v = RoughRecursion.eval FourthRough.oracle list22 v := by
  change (if v < 10201 then FourthRouted.oracle v else q21 base v - 101 * (q21 base (v/101) - 1060)) =
    (if v < 10201 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list21 v -
      101 * (RoughRecursion.eval FourthRough.oracle list21 (v/101) - FourthRough.oracle 100))
  rw [← sound21 cert v, ← sound21 cert (v/101), a22]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a23 : FourthRough.oracle 102 = 1161 := by rough_kernel_refl
theorem sound23 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q23 base v = RoughRecursion.eval FourthRough.oracle list23 v := by
  change (if v < 10609 then FourthRouted.oracle v else q22 base v - 103 * (q22 base (v/103) - 1161)) =
    (if v < 10609 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list22 v -
      103 * (RoughRecursion.eval FourthRough.oracle list22 (v/103) - FourthRough.oracle 102))
  rw [← sound22 cert v, ← sound22 cert (v/103), a23]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a24 : FourthRough.oracle 106 = 1264 := by rough_kernel_refl
theorem sound24 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q24 base v = RoughRecursion.eval FourthRough.oracle list24 v := by
  change (if v < 11449 then FourthRouted.oracle v else q23 base v - 107 * (q23 base (v/107) - 1264)) =
    (if v < 11449 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list23 v -
      107 * (RoughRecursion.eval FourthRough.oracle list23 (v/107) - FourthRough.oracle 106))
  rw [← sound23 cert v, ← sound23 cert (v/107), a24]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a25 : FourthRough.oracle 108 = 1371 := by rough_kernel_refl
theorem sound25 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q25 base v = RoughRecursion.eval FourthRough.oracle list25 v := by
  change (if v < 11881 then FourthRouted.oracle v else q24 base v - 109 * (q24 base (v/109) - 1371)) =
    (if v < 11881 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list24 v -
      109 * (RoughRecursion.eval FourthRough.oracle list24 (v/109) - FourthRough.oracle 108))
  rw [← sound24 cert v, ← sound24 cert (v/109), a25]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a26 : FourthRough.oracle 112 = 1480 := by rough_kernel_refl
theorem sound26 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q26 base v = RoughRecursion.eval FourthRough.oracle list26 v := by
  change (if v < 12769 then FourthRouted.oracle v else q25 base v - 113 * (q25 base (v/113) - 1480)) =
    (if v < 12769 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list25 v -
      113 * (RoughRecursion.eval FourthRough.oracle list25 (v/113) - FourthRough.oracle 112))
  rw [← sound25 cert v, ← sound25 cert (v/113), a26]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a27 : FourthRough.oracle 126 = 1593 := by rough_kernel_refl
theorem sound27 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q27 base v = RoughRecursion.eval FourthRough.oracle list27 v := by
  change (if v < 16129 then FourthRouted.oracle v else q26 base v - 127 * (q26 base (v/127) - 1593)) =
    (if v < 16129 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list26 v -
      127 * (RoughRecursion.eval FourthRough.oracle list26 (v/127) - FourthRough.oracle 126))
  rw [← sound26 cert v, ← sound26 cert (v/127), a27]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a28 : FourthRough.oracle 130 = 1720 := by rough_kernel_refl
theorem sound28 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q28 base v = RoughRecursion.eval FourthRough.oracle list28 v := by
  change (if v < 17161 then FourthRouted.oracle v else q27 base v - 131 * (q27 base (v/131) - 1720)) =
    (if v < 17161 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list27 v -
      131 * (RoughRecursion.eval FourthRough.oracle list27 (v/131) - FourthRough.oracle 130))
  rw [← sound27 cert v, ← sound27 cert (v/131), a28]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a29 : FourthRough.oracle 136 = 1851 := by rough_kernel_refl
theorem sound29 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q29 base v = RoughRecursion.eval FourthRough.oracle list29 v := by
  change (if v < 18769 then FourthRouted.oracle v else q28 base v - 137 * (q28 base (v/137) - 1851)) =
    (if v < 18769 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list28 v -
      137 * (RoughRecursion.eval FourthRough.oracle list28 (v/137) - FourthRough.oracle 136))
  rw [← sound28 cert v, ← sound28 cert (v/137), a29]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a30 : FourthRough.oracle 138 = 1988 := by rough_kernel_refl
theorem sound30 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q30 base v = RoughRecursion.eval FourthRough.oracle list30 v := by
  change (if v < 19321 then FourthRouted.oracle v else q29 base v - 139 * (q29 base (v/139) - 1988)) =
    (if v < 19321 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list29 v -
      139 * (RoughRecursion.eval FourthRough.oracle list29 (v/139) - FourthRough.oracle 138))
  rw [← sound29 cert v, ← sound29 cert (v/139), a30]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a31 : FourthRough.oracle 148 = 2127 := by rough_kernel_refl
theorem sound31 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q31 base v = RoughRecursion.eval FourthRough.oracle list31 v := by
  change (if v < 22201 then FourthRouted.oracle v else q30 base v - 149 * (q30 base (v/149) - 2127)) =
    (if v < 22201 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list30 v -
      149 * (RoughRecursion.eval FourthRough.oracle list30 (v/149) - FourthRough.oracle 148))
  rw [← sound30 cert v, ← sound30 cert (v/149), a31]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a32 : FourthRough.oracle 150 = 2276 := by rough_kernel_refl
theorem sound32 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q32 base v = RoughRecursion.eval FourthRough.oracle list32 v := by
  change (if v < 22801 then FourthRouted.oracle v else q31 base v - 151 * (q31 base (v/151) - 2276)) =
    (if v < 22801 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list31 v -
      151 * (RoughRecursion.eval FourthRough.oracle list31 (v/151) - FourthRough.oracle 150))
  rw [← sound31 cert v, ← sound31 cert (v/151), a32]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a33 : FourthRough.oracle 156 = 2427 := by rough_kernel_refl
theorem sound33 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q33 base v = RoughRecursion.eval FourthRough.oracle list33 v := by
  change (if v < 24649 then FourthRouted.oracle v else q32 base v - 157 * (q32 base (v/157) - 2427)) =
    (if v < 24649 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list32 v -
      157 * (RoughRecursion.eval FourthRough.oracle list32 (v/157) - FourthRough.oracle 156))
  rw [← sound32 cert v, ← sound32 cert (v/157), a33]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a34 : FourthRough.oracle 162 = 2584 := by rough_kernel_refl
theorem sound34 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q34 base v = RoughRecursion.eval FourthRough.oracle list34 v := by
  change (if v < 26569 then FourthRouted.oracle v else q33 base v - 163 * (q33 base (v/163) - 2584)) =
    (if v < 26569 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list33 v -
      163 * (RoughRecursion.eval FourthRough.oracle list33 (v/163) - FourthRough.oracle 162))
  rw [← sound33 cert v, ← sound33 cert (v/163), a34]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a35 : FourthRough.oracle 166 = 2747 := by rough_kernel_refl
theorem sound35 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q35 base v = RoughRecursion.eval FourthRough.oracle list35 v := by
  change (if v < 27889 then FourthRouted.oracle v else q34 base v - 167 * (q34 base (v/167) - 2747)) =
    (if v < 27889 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list34 v -
      167 * (RoughRecursion.eval FourthRough.oracle list34 (v/167) - FourthRough.oracle 166))
  rw [← sound34 cert v, ← sound34 cert (v/167), a35]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a36 : FourthRough.oracle 172 = 2914 := by rough_kernel_refl
theorem sound36 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q36 base v = RoughRecursion.eval FourthRough.oracle list36 v := by
  change (if v < 29929 then FourthRouted.oracle v else q35 base v - 173 * (q35 base (v/173) - 2914)) =
    (if v < 29929 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list35 v -
      173 * (RoughRecursion.eval FourthRough.oracle list35 (v/173) - FourthRough.oracle 172))
  rw [← sound35 cert v, ← sound35 cert (v/173), a36]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a37 : FourthRough.oracle 178 = 3087 := by rough_kernel_refl
theorem sound37 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q37 base v = RoughRecursion.eval FourthRough.oracle list37 v := by
  change (if v < 32041 then FourthRouted.oracle v else q36 base v - 179 * (q36 base (v/179) - 3087)) =
    (if v < 32041 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list36 v -
      179 * (RoughRecursion.eval FourthRough.oracle list36 (v/179) - FourthRough.oracle 178))
  rw [← sound36 cert v, ← sound36 cert (v/179), a37]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a38 : FourthRough.oracle 180 = 3266 := by rough_kernel_refl
theorem sound38 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q38 base v = RoughRecursion.eval FourthRough.oracle list38 v := by
  change (if v < 32761 then FourthRouted.oracle v else q37 base v - 181 * (q37 base (v/181) - 3266)) =
    (if v < 32761 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list37 v -
      181 * (RoughRecursion.eval FourthRough.oracle list37 (v/181) - FourthRough.oracle 180))
  rw [← sound37 cert v, ← sound37 cert (v/181), a38]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a39 : FourthRough.oracle 190 = 3447 := by rough_kernel_refl
theorem sound39 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q39 base v = RoughRecursion.eval FourthRough.oracle list39 v := by
  change (if v < 36481 then FourthRouted.oracle v else q38 base v - 191 * (q38 base (v/191) - 3447)) =
    (if v < 36481 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list38 v -
      191 * (RoughRecursion.eval FourthRough.oracle list38 (v/191) - FourthRough.oracle 190))
  rw [← sound38 cert v, ← sound38 cert (v/191), a39]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a40 : FourthRough.oracle 192 = 3638 := by rough_kernel_refl
theorem sound40 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q40 base v = RoughRecursion.eval FourthRough.oracle list40 v := by
  change (if v < 37249 then FourthRouted.oracle v else q39 base v - 193 * (q39 base (v/193) - 3638)) =
    (if v < 37249 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list39 v -
      193 * (RoughRecursion.eval FourthRough.oracle list39 (v/193) - FourthRough.oracle 192))
  rw [← sound39 cert v, ← sound39 cert (v/193), a40]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a41 : FourthRough.oracle 196 = 3831 := by rough_kernel_refl
theorem sound41 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q41 base v = RoughRecursion.eval FourthRough.oracle list41 v := by
  change (if v < 38809 then FourthRouted.oracle v else q40 base v - 197 * (q40 base (v/197) - 3831)) =
    (if v < 38809 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list40 v -
      197 * (RoughRecursion.eval FourthRough.oracle list40 (v/197) - FourthRough.oracle 196))
  rw [← sound40 cert v, ← sound40 cert (v/197), a41]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a42 : FourthRough.oracle 198 = 4028 := by rough_kernel_refl
theorem sound42 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q42 base v = RoughRecursion.eval FourthRough.oracle list42 v := by
  change (if v < 39601 then FourthRouted.oracle v else q41 base v - 199 * (q41 base (v/199) - 4028)) =
    (if v < 39601 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list41 v -
      199 * (RoughRecursion.eval FourthRough.oracle list41 (v/199) - FourthRough.oracle 198))
  rw [← sound41 cert v, ← sound41 cert (v/199), a42]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a43 : FourthRough.oracle 210 = 4227 := by rough_kernel_refl
theorem sound43 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q43 base v = RoughRecursion.eval FourthRough.oracle list43 v := by
  change (if v < 44521 then FourthRouted.oracle v else q42 base v - 211 * (q42 base (v/211) - 4227)) =
    (if v < 44521 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list42 v -
      211 * (RoughRecursion.eval FourthRough.oracle list42 (v/211) - FourthRough.oracle 210))
  rw [← sound42 cert v, ← sound42 cert (v/211), a43]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a44 : FourthRough.oracle 222 = 4438 := by rough_kernel_refl
theorem sound44 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q44 base v = RoughRecursion.eval FourthRough.oracle list44 v := by
  change (if v < 49729 then FourthRouted.oracle v else q43 base v - 223 * (q43 base (v/223) - 4438)) =
    (if v < 49729 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list43 v -
      223 * (RoughRecursion.eval FourthRough.oracle list43 (v/223) - FourthRough.oracle 222))
  rw [← sound43 cert v, ← sound43 cert (v/223), a44]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a45 : FourthRough.oracle 226 = 4661 := by rough_kernel_refl
theorem sound45 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q45 base v = RoughRecursion.eval FourthRough.oracle list45 v := by
  change (if v < 51529 then FourthRouted.oracle v else q44 base v - 227 * (q44 base (v/227) - 4661)) =
    (if v < 51529 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list44 v -
      227 * (RoughRecursion.eval FourthRough.oracle list44 (v/227) - FourthRough.oracle 226))
  rw [← sound44 cert v, ← sound44 cert (v/227), a45]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a46 : FourthRough.oracle 228 = 4888 := by rough_kernel_refl
theorem sound46 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q46 base v = RoughRecursion.eval FourthRough.oracle list46 v := by
  change (if v < 52441 then FourthRouted.oracle v else q45 base v - 229 * (q45 base (v/229) - 4888)) =
    (if v < 52441 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list45 v -
      229 * (RoughRecursion.eval FourthRough.oracle list45 (v/229) - FourthRough.oracle 228))
  rw [← sound45 cert v, ← sound45 cert (v/229), a46]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a47 : FourthRough.oracle 232 = 5117 := by rough_kernel_refl
theorem sound47 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q47 base v = RoughRecursion.eval FourthRough.oracle list47 v := by
  change (if v < 54289 then FourthRouted.oracle v else q46 base v - 233 * (q46 base (v/233) - 5117)) =
    (if v < 54289 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list46 v -
      233 * (RoughRecursion.eval FourthRough.oracle list46 (v/233) - FourthRough.oracle 232))
  rw [← sound46 cert v, ← sound46 cert (v/233), a47]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a48 : FourthRough.oracle 238 = 5350 := by rough_kernel_refl
theorem sound48 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q48 base v = RoughRecursion.eval FourthRough.oracle list48 v := by
  change (if v < 57121 then FourthRouted.oracle v else q47 base v - 239 * (q47 base (v/239) - 5350)) =
    (if v < 57121 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list47 v -
      239 * (RoughRecursion.eval FourthRough.oracle list47 (v/239) - FourthRough.oracle 238))
  rw [← sound47 cert v, ← sound47 cert (v/239), a48]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a49 : FourthRough.oracle 240 = 5589 := by rough_kernel_refl
theorem sound49 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q49 base v = RoughRecursion.eval FourthRough.oracle list49 v := by
  change (if v < 58081 then FourthRouted.oracle v else q48 base v - 241 * (q48 base (v/241) - 5589)) =
    (if v < 58081 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list48 v -
      241 * (RoughRecursion.eval FourthRough.oracle list48 (v/241) - FourthRough.oracle 240))
  rw [← sound48 cert v, ← sound48 cert (v/241), a49]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a50 : FourthRough.oracle 250 = 5830 := by rough_kernel_refl
theorem sound50 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q50 base v = RoughRecursion.eval FourthRough.oracle list50 v := by
  change (if v < 63001 then FourthRouted.oracle v else q49 base v - 251 * (q49 base (v/251) - 5830)) =
    (if v < 63001 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list49 v -
      251 * (RoughRecursion.eval FourthRough.oracle list49 (v/251) - FourthRough.oracle 250))
  rw [← sound49 cert v, ← sound49 cert (v/251), a50]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a51 : FourthRough.oracle 256 = 6081 := by rough_kernel_refl
theorem sound51 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q51 base v = RoughRecursion.eval FourthRough.oracle list51 v := by
  change (if v < 66049 then FourthRouted.oracle v else q50 base v - 257 * (q50 base (v/257) - 6081)) =
    (if v < 66049 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list50 v -
      257 * (RoughRecursion.eval FourthRough.oracle list50 (v/257) - FourthRough.oracle 256))
  rw [← sound50 cert v, ← sound50 cert (v/257), a51]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a52 : FourthRough.oracle 262 = 6338 := by rough_kernel_refl
theorem sound52 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q52 base v = RoughRecursion.eval FourthRough.oracle list52 v := by
  change (if v < 69169 then FourthRouted.oracle v else q51 base v - 263 * (q51 base (v/263) - 6338)) =
    (if v < 69169 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list51 v -
      263 * (RoughRecursion.eval FourthRough.oracle list51 (v/263) - FourthRough.oracle 262))
  rw [← sound51 cert v, ← sound51 cert (v/263), a52]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a53 : FourthRough.oracle 268 = 6601 := by rough_kernel_refl
theorem sound53 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q53 base v = RoughRecursion.eval FourthRough.oracle list53 v := by
  change (if v < 72361 then FourthRouted.oracle v else q52 base v - 269 * (q52 base (v/269) - 6601)) =
    (if v < 72361 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list52 v -
      269 * (RoughRecursion.eval FourthRough.oracle list52 (v/269) - FourthRough.oracle 268))
  rw [← sound52 cert v, ← sound52 cert (v/269), a53]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a54 : FourthRough.oracle 270 = 6870 := by rough_kernel_refl
theorem sound54 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q54 base v = RoughRecursion.eval FourthRough.oracle list54 v := by
  change (if v < 73441 then FourthRouted.oracle v else q53 base v - 271 * (q53 base (v/271) - 6870)) =
    (if v < 73441 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list53 v -
      271 * (RoughRecursion.eval FourthRough.oracle list53 (v/271) - FourthRough.oracle 270))
  rw [← sound53 cert v, ← sound53 cert (v/271), a54]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a55 : FourthRough.oracle 276 = 7141 := by rough_kernel_refl
theorem sound55 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q55 base v = RoughRecursion.eval FourthRough.oracle list55 v := by
  change (if v < 76729 then FourthRouted.oracle v else q54 base v - 277 * (q54 base (v/277) - 7141)) =
    (if v < 76729 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list54 v -
      277 * (RoughRecursion.eval FourthRough.oracle list54 (v/277) - FourthRough.oracle 276))
  rw [← sound54 cert v, ← sound54 cert (v/277), a55]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a56 : FourthRough.oracle 280 = 7418 := by rough_kernel_refl
theorem sound56 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q56 base v = RoughRecursion.eval FourthRough.oracle list56 v := by
  change (if v < 78961 then FourthRouted.oracle v else q55 base v - 281 * (q55 base (v/281) - 7418)) =
    (if v < 78961 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list55 v -
      281 * (RoughRecursion.eval FourthRough.oracle list55 (v/281) - FourthRough.oracle 280))
  rw [← sound55 cert v, ← sound55 cert (v/281), a56]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a57 : FourthRough.oracle 282 = 7699 := by rough_kernel_refl
theorem sound57 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q57 base v = RoughRecursion.eval FourthRough.oracle list57 v := by
  change (if v < 80089 then FourthRouted.oracle v else q56 base v - 283 * (q56 base (v/283) - 7699)) =
    (if v < 80089 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list56 v -
      283 * (RoughRecursion.eval FourthRough.oracle list56 (v/283) - FourthRough.oracle 282))
  rw [← sound56 cert v, ← sound56 cert (v/283), a57]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a58 : FourthRough.oracle 292 = 7982 := by rough_kernel_refl
theorem sound58 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q58 base v = RoughRecursion.eval FourthRough.oracle list58 v := by
  change (if v < 85849 then FourthRouted.oracle v else q57 base v - 293 * (q57 base (v/293) - 7982)) =
    (if v < 85849 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list57 v -
      293 * (RoughRecursion.eval FourthRough.oracle list57 (v/293) - FourthRough.oracle 292))
  rw [← sound57 cert v, ← sound57 cert (v/293), a58]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a59 : FourthRough.oracle 306 = 8275 := by rough_kernel_refl
theorem sound59 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q59 base v = RoughRecursion.eval FourthRough.oracle list59 v := by
  change (if v < 94249 then FourthRouted.oracle v else q58 base v - 307 * (q58 base (v/307) - 8275)) =
    (if v < 94249 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list58 v -
      307 * (RoughRecursion.eval FourthRough.oracle list58 (v/307) - FourthRough.oracle 306))
  rw [← sound58 cert v, ← sound58 cert (v/307), a59]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a60 : FourthRough.oracle 310 = 8582 := by rough_kernel_refl
theorem sound60 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q60 base v = RoughRecursion.eval FourthRough.oracle list60 v := by
  change (if v < 96721 then FourthRouted.oracle v else q59 base v - 311 * (q59 base (v/311) - 8582)) =
    (if v < 96721 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list59 v -
      311 * (RoughRecursion.eval FourthRough.oracle list59 (v/311) - FourthRough.oracle 310))
  rw [← sound59 cert v, ← sound59 cert (v/311), a60]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a61 : FourthRough.oracle 312 = 8893 := by rough_kernel_refl
theorem sound61 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q61 base v = RoughRecursion.eval FourthRough.oracle list61 v := by
  change (if v < 97969 then FourthRouted.oracle v else q60 base v - 313 * (q60 base (v/313) - 8893)) =
    (if v < 97969 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list60 v -
      313 * (RoughRecursion.eval FourthRough.oracle list60 (v/313) - FourthRough.oracle 312))
  rw [← sound60 cert v, ← sound60 cert (v/313), a61]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a62 : FourthRough.oracle 316 = 9206 := by rough_kernel_refl
theorem sound62 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q62 base v = RoughRecursion.eval FourthRough.oracle list62 v := by
  change (if v < 100489 then FourthRouted.oracle v else q61 base v - 317 * (q61 base (v/317) - 9206)) =
    (if v < 100489 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list61 v -
      317 * (RoughRecursion.eval FourthRough.oracle list61 (v/317) - FourthRough.oracle 316))
  rw [← sound61 cert v, ← sound61 cert (v/317), a62]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a63 : FourthRough.oracle 330 = 9523 := by rough_kernel_refl
theorem sound63 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q63 base v = RoughRecursion.eval FourthRough.oracle list63 v := by
  change (if v < 109561 then FourthRouted.oracle v else q62 base v - 331 * (q62 base (v/331) - 9523)) =
    (if v < 109561 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list62 v -
      331 * (RoughRecursion.eval FourthRough.oracle list62 (v/331) - FourthRough.oracle 330))
  rw [← sound62 cert v, ← sound62 cert (v/331), a63]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a64 : FourthRough.oracle 336 = 9854 := by rough_kernel_refl
theorem sound64 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q64 base v = RoughRecursion.eval FourthRough.oracle list64 v := by
  change (if v < 113569 then FourthRouted.oracle v else q63 base v - 337 * (q63 base (v/337) - 9854)) =
    (if v < 113569 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list63 v -
      337 * (RoughRecursion.eval FourthRough.oracle list63 (v/337) - FourthRough.oracle 336))
  rw [← sound63 cert v, ← sound63 cert (v/337), a64]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a65 : FourthRough.oracle 346 = 10191 := by rough_kernel_refl
theorem sound65 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q65 base v = RoughRecursion.eval FourthRough.oracle list65 v := by
  change (if v < 120409 then FourthRouted.oracle v else q64 base v - 347 * (q64 base (v/347) - 10191)) =
    (if v < 120409 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list64 v -
      347 * (RoughRecursion.eval FourthRough.oracle list64 (v/347) - FourthRough.oracle 346))
  rw [← sound64 cert v, ← sound64 cert (v/347), a65]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a66 : FourthRough.oracle 348 = 10538 := by rough_kernel_refl
theorem sound66 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q66 base v = RoughRecursion.eval FourthRough.oracle list66 v := by
  change (if v < 121801 then FourthRouted.oracle v else q65 base v - 349 * (q65 base (v/349) - 10538)) =
    (if v < 121801 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list65 v -
      349 * (RoughRecursion.eval FourthRough.oracle list65 (v/349) - FourthRough.oracle 348))
  rw [← sound65 cert v, ← sound65 cert (v/349), a66]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a67 : FourthRough.oracle 352 = 10887 := by rough_kernel_refl
theorem sound67 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q67 base v = RoughRecursion.eval FourthRough.oracle list67 v := by
  change (if v < 124609 then FourthRouted.oracle v else q66 base v - 353 * (q66 base (v/353) - 10887)) =
    (if v < 124609 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list66 v -
      353 * (RoughRecursion.eval FourthRough.oracle list66 (v/353) - FourthRough.oracle 352))
  rw [← sound66 cert v, ← sound66 cert (v/353), a67]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a68 : FourthRough.oracle 358 = 11240 := by rough_kernel_refl
theorem sound68 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q68 base v = RoughRecursion.eval FourthRough.oracle list68 v := by
  change (if v < 128881 then FourthRouted.oracle v else q67 base v - 359 * (q67 base (v/359) - 11240)) =
    (if v < 128881 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list67 v -
      359 * (RoughRecursion.eval FourthRough.oracle list67 (v/359) - FourthRough.oracle 358))
  rw [← sound67 cert v, ← sound67 cert (v/359), a68]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a69 : FourthRough.oracle 366 = 11599 := by rough_kernel_refl
theorem sound69 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q69 base v = RoughRecursion.eval FourthRough.oracle list69 v := by
  change (if v < 134689 then FourthRouted.oracle v else q68 base v - 367 * (q68 base (v/367) - 11599)) =
    (if v < 134689 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list68 v -
      367 * (RoughRecursion.eval FourthRough.oracle list68 (v/367) - FourthRough.oracle 366))
  rw [← sound68 cert v, ← sound68 cert (v/367), a69]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a70 : FourthRough.oracle 372 = 11966 := by rough_kernel_refl
theorem sound70 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q70 base v = RoughRecursion.eval FourthRough.oracle list70 v := by
  change (if v < 139129 then FourthRouted.oracle v else q69 base v - 373 * (q69 base (v/373) - 11966)) =
    (if v < 139129 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list69 v -
      373 * (RoughRecursion.eval FourthRough.oracle list69 (v/373) - FourthRough.oracle 372))
  rw [← sound69 cert v, ← sound69 cert (v/373), a70]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a71 : FourthRough.oracle 378 = 12339 := by rough_kernel_refl
theorem sound71 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q71 base v = RoughRecursion.eval FourthRough.oracle list71 v := by
  change (if v < 143641 then FourthRouted.oracle v else q70 base v - 379 * (q70 base (v/379) - 12339)) =
    (if v < 143641 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list70 v -
      379 * (RoughRecursion.eval FourthRough.oracle list70 (v/379) - FourthRough.oracle 378))
  rw [← sound70 cert v, ← sound70 cert (v/379), a71]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a72 : FourthRough.oracle 382 = 12718 := by rough_kernel_refl
theorem sound72 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q72 base v = RoughRecursion.eval FourthRough.oracle list72 v := by
  change (if v < 146689 then FourthRouted.oracle v else q71 base v - 383 * (q71 base (v/383) - 12718)) =
    (if v < 146689 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list71 v -
      383 * (RoughRecursion.eval FourthRough.oracle list71 (v/383) - FourthRough.oracle 382))
  rw [← sound71 cert v, ← sound71 cert (v/383), a72]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a73 : FourthRough.oracle 388 = 13101 := by rough_kernel_refl
theorem sound73 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q73 base v = RoughRecursion.eval FourthRough.oracle list73 v := by
  change (if v < 151321 then FourthRouted.oracle v else q72 base v - 389 * (q72 base (v/389) - 13101)) =
    (if v < 151321 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list72 v -
      389 * (RoughRecursion.eval FourthRough.oracle list72 (v/389) - FourthRough.oracle 388))
  rw [← sound72 cert v, ← sound72 cert (v/389), a73]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a74 : FourthRough.oracle 396 = 13490 := by rough_kernel_refl
theorem sound74 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q74 base v = RoughRecursion.eval FourthRough.oracle list74 v := by
  change (if v < 157609 then FourthRouted.oracle v else q73 base v - 397 * (q73 base (v/397) - 13490)) =
    (if v < 157609 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list73 v -
      397 * (RoughRecursion.eval FourthRough.oracle list73 (v/397) - FourthRough.oracle 396))
  rw [← sound73 cert v, ← sound73 cert (v/397), a74]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a75 : FourthRough.oracle 400 = 13887 := by rough_kernel_refl
theorem sound75 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q75 base v = RoughRecursion.eval FourthRough.oracle list75 v := by
  change (if v < 160801 then FourthRouted.oracle v else q74 base v - 401 * (q74 base (v/401) - 13887)) =
    (if v < 160801 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list74 v -
      401 * (RoughRecursion.eval FourthRough.oracle list74 (v/401) - FourthRough.oracle 400))
  rw [← sound74 cert v, ← sound74 cert (v/401), a75]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a76 : FourthRough.oracle 408 = 14288 := by rough_kernel_refl
theorem sound76 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q76 base v = RoughRecursion.eval FourthRough.oracle list76 v := by
  change (if v < 167281 then FourthRouted.oracle v else q75 base v - 409 * (q75 base (v/409) - 14288)) =
    (if v < 167281 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list75 v -
      409 * (RoughRecursion.eval FourthRough.oracle list75 (v/409) - FourthRough.oracle 408))
  rw [← sound75 cert v, ← sound75 cert (v/409), a76]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a77 : FourthRough.oracle 418 = 14697 := by rough_kernel_refl
theorem sound77 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q77 base v = RoughRecursion.eval FourthRough.oracle list77 v := by
  change (if v < 175561 then FourthRouted.oracle v else q76 base v - 419 * (q76 base (v/419) - 14697)) =
    (if v < 175561 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list76 v -
      419 * (RoughRecursion.eval FourthRough.oracle list76 (v/419) - FourthRough.oracle 418))
  rw [← sound76 cert v, ← sound76 cert (v/419), a77]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a78 : FourthRough.oracle 420 = 15116 := by rough_kernel_refl
theorem sound78 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q78 base v = RoughRecursion.eval FourthRough.oracle list78 v := by
  change (if v < 177241 then FourthRouted.oracle v else q77 base v - 421 * (q77 base (v/421) - 15116)) =
    (if v < 177241 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list77 v -
      421 * (RoughRecursion.eval FourthRough.oracle list77 (v/421) - FourthRough.oracle 420))
  rw [← sound77 cert v, ← sound77 cert (v/421), a78]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a79 : FourthRough.oracle 430 = 15537 := by rough_kernel_refl
theorem sound79 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q79 base v = RoughRecursion.eval FourthRough.oracle list79 v := by
  change (if v < 185761 then FourthRouted.oracle v else q78 base v - 431 * (q78 base (v/431) - 15537)) =
    (if v < 185761 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list78 v -
      431 * (RoughRecursion.eval FourthRough.oracle list78 (v/431) - FourthRough.oracle 430))
  rw [← sound78 cert v, ← sound78 cert (v/431), a79]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a80 : FourthRough.oracle 432 = 15968 := by rough_kernel_refl
theorem sound80 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q80 base v = RoughRecursion.eval FourthRough.oracle list80 v := by
  change (if v < 187489 then FourthRouted.oracle v else q79 base v - 433 * (q79 base (v/433) - 15968)) =
    (if v < 187489 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list79 v -
      433 * (RoughRecursion.eval FourthRough.oracle list79 (v/433) - FourthRough.oracle 432))
  rw [← sound79 cert v, ← sound79 cert (v/433), a80]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a81 : FourthRough.oracle 438 = 16401 := by rough_kernel_refl
theorem sound81 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q81 base v = RoughRecursion.eval FourthRough.oracle list81 v := by
  change (if v < 192721 then FourthRouted.oracle v else q80 base v - 439 * (q80 base (v/439) - 16401)) =
    (if v < 192721 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list80 v -
      439 * (RoughRecursion.eval FourthRough.oracle list80 (v/439) - FourthRough.oracle 438))
  rw [← sound80 cert v, ← sound80 cert (v/439), a81]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a82 : FourthRough.oracle 442 = 16840 := by rough_kernel_refl
theorem sound82 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q82 base v = RoughRecursion.eval FourthRough.oracle list82 v := by
  change (if v < 196249 then FourthRouted.oracle v else q81 base v - 443 * (q81 base (v/443) - 16840)) =
    (if v < 196249 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list81 v -
      443 * (RoughRecursion.eval FourthRough.oracle list81 (v/443) - FourthRough.oracle 442))
  rw [← sound81 cert v, ← sound81 cert (v/443), a82]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a83 : FourthRough.oracle 448 = 17283 := by rough_kernel_refl
theorem sound83 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q83 base v = RoughRecursion.eval FourthRough.oracle list83 v := by
  change (if v < 201601 then FourthRouted.oracle v else q82 base v - 449 * (q82 base (v/449) - 17283)) =
    (if v < 201601 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list82 v -
      449 * (RoughRecursion.eval FourthRough.oracle list82 (v/449) - FourthRough.oracle 448))
  rw [← sound82 cert v, ← sound82 cert (v/449), a83]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a84 : FourthRough.oracle 456 = 17732 := by rough_kernel_refl
theorem sound84 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q84 base v = RoughRecursion.eval FourthRough.oracle list84 v := by
  change (if v < 208849 then FourthRouted.oracle v else q83 base v - 457 * (q83 base (v/457) - 17732)) =
    (if v < 208849 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list83 v -
      457 * (RoughRecursion.eval FourthRough.oracle list83 (v/457) - FourthRough.oracle 456))
  rw [← sound83 cert v, ← sound83 cert (v/457), a84]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a85 : FourthRough.oracle 460 = 18189 := by rough_kernel_refl
theorem sound85 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q85 base v = RoughRecursion.eval FourthRough.oracle list85 v := by
  change (if v < 212521 then FourthRouted.oracle v else q84 base v - 461 * (q84 base (v/461) - 18189)) =
    (if v < 212521 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list84 v -
      461 * (RoughRecursion.eval FourthRough.oracle list84 (v/461) - FourthRough.oracle 460))
  rw [← sound84 cert v, ← sound84 cert (v/461), a85]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a86 : FourthRough.oracle 462 = 18650 := by rough_kernel_refl
theorem sound86 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q86 base v = RoughRecursion.eval FourthRough.oracle list86 v := by
  change (if v < 214369 then FourthRouted.oracle v else q85 base v - 463 * (q85 base (v/463) - 18650)) =
    (if v < 214369 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list85 v -
      463 * (RoughRecursion.eval FourthRough.oracle list85 (v/463) - FourthRough.oracle 462))
  rw [← sound85 cert v, ← sound85 cert (v/463), a86]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a87 : FourthRough.oracle 466 = 19113 := by rough_kernel_refl
theorem sound87 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q87 base v = RoughRecursion.eval FourthRough.oracle list87 v := by
  change (if v < 218089 then FourthRouted.oracle v else q86 base v - 467 * (q86 base (v/467) - 19113)) =
    (if v < 218089 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list86 v -
      467 * (RoughRecursion.eval FourthRough.oracle list86 (v/467) - FourthRough.oracle 466))
  rw [← sound86 cert v, ← sound86 cert (v/467), a87]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a88 : FourthRough.oracle 478 = 19580 := by rough_kernel_refl
theorem sound88 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q88 base v = RoughRecursion.eval FourthRough.oracle list88 v := by
  change (if v < 229441 then FourthRouted.oracle v else q87 base v - 479 * (q87 base (v/479) - 19580)) =
    (if v < 229441 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list87 v -
      479 * (RoughRecursion.eval FourthRough.oracle list87 (v/479) - FourthRough.oracle 478))
  rw [← sound87 cert v, ← sound87 cert (v/479), a88]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a89 : FourthRough.oracle 486 = 20059 := by rough_kernel_refl
theorem sound89 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q89 base v = RoughRecursion.eval FourthRough.oracle list89 v := by
  change (if v < 237169 then FourthRouted.oracle v else q88 base v - 487 * (q88 base (v/487) - 20059)) =
    (if v < 237169 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list88 v -
      487 * (RoughRecursion.eval FourthRough.oracle list88 (v/487) - FourthRough.oracle 486))
  rw [← sound88 cert v, ← sound88 cert (v/487), a89]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a90 : FourthRough.oracle 490 = 20546 := by rough_kernel_refl
theorem sound90 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q90 base v = RoughRecursion.eval FourthRough.oracle list90 v := by
  change (if v < 241081 then FourthRouted.oracle v else q89 base v - 491 * (q89 base (v/491) - 20546)) =
    (if v < 241081 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list89 v -
      491 * (RoughRecursion.eval FourthRough.oracle list89 (v/491) - FourthRough.oracle 490))
  rw [← sound89 cert v, ← sound89 cert (v/491), a90]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a91 : FourthRough.oracle 498 = 21037 := by rough_kernel_refl
theorem sound91 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q91 base v = RoughRecursion.eval FourthRough.oracle list91 v := by
  change (if v < 249001 then FourthRouted.oracle v else q90 base v - 499 * (q90 base (v/499) - 21037)) =
    (if v < 249001 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list90 v -
      499 * (RoughRecursion.eval FourthRough.oracle list90 (v/499) - FourthRough.oracle 498))
  rw [← sound90 cert v, ← sound90 cert (v/499), a91]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a92 : FourthRough.oracle 502 = 21536 := by rough_kernel_refl
theorem sound92 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q92 base v = RoughRecursion.eval FourthRough.oracle list92 v := by
  change (if v < 253009 then FourthRouted.oracle v else q91 base v - 503 * (q91 base (v/503) - 21536)) =
    (if v < 253009 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list91 v -
      503 * (RoughRecursion.eval FourthRough.oracle list91 (v/503) - FourthRough.oracle 502))
  rw [← sound91 cert v, ← sound91 cert (v/503), a92]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a93 : FourthRough.oracle 508 = 22039 := by rough_kernel_refl
theorem sound93 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q93 base v = RoughRecursion.eval FourthRough.oracle list93 v := by
  change (if v < 259081 then FourthRouted.oracle v else q92 base v - 509 * (q92 base (v/509) - 22039)) =
    (if v < 259081 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list92 v -
      509 * (RoughRecursion.eval FourthRough.oracle list92 (v/509) - FourthRough.oracle 508))
  rw [← sound92 cert v, ← sound92 cert (v/509), a93]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a94 : FourthRough.oracle 520 = 22548 := by rough_kernel_refl
theorem sound94 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q94 base v = RoughRecursion.eval FourthRough.oracle list94 v := by
  change (if v < 271441 then FourthRouted.oracle v else q93 base v - 521 * (q93 base (v/521) - 22548)) =
    (if v < 271441 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list93 v -
      521 * (RoughRecursion.eval FourthRough.oracle list93 (v/521) - FourthRough.oracle 520))
  rw [← sound93 cert v, ← sound93 cert (v/521), a94]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a95 : FourthRough.oracle 522 = 23069 := by rough_kernel_refl
theorem sound95 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q95 base v = RoughRecursion.eval FourthRough.oracle list95 v := by
  change (if v < 273529 then FourthRouted.oracle v else q94 base v - 523 * (q94 base (v/523) - 23069)) =
    (if v < 273529 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list94 v -
      523 * (RoughRecursion.eval FourthRough.oracle list94 (v/523) - FourthRough.oracle 522))
  rw [← sound94 cert v, ← sound94 cert (v/523), a95]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a96 : FourthRough.oracle 540 = 23592 := by rough_kernel_refl
theorem sound96 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q96 base v = RoughRecursion.eval FourthRough.oracle list96 v := by
  change (if v < 292681 then FourthRouted.oracle v else q95 base v - 541 * (q95 base (v/541) - 23592)) =
    (if v < 292681 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list95 v -
      541 * (RoughRecursion.eval FourthRough.oracle list95 (v/541) - FourthRough.oracle 540))
  rw [← sound95 cert v, ← sound95 cert (v/541), a96]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a97 : FourthRough.oracle 546 = 24133 := by rough_kernel_refl
theorem sound97 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q97 base v = RoughRecursion.eval FourthRough.oracle list97 v := by
  change (if v < 299209 then FourthRouted.oracle v else q96 base v - 547 * (q96 base (v/547) - 24133)) =
    (if v < 299209 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list96 v -
      547 * (RoughRecursion.eval FourthRough.oracle list96 (v/547) - FourthRough.oracle 546))
  rw [← sound96 cert v, ← sound96 cert (v/547), a97]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a98 : FourthRough.oracle 556 = 24680 := by rough_kernel_refl
theorem sound98 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q98 base v = RoughRecursion.eval FourthRough.oracle list98 v := by
  change (if v < 310249 then FourthRouted.oracle v else q97 base v - 557 * (q97 base (v/557) - 24680)) =
    (if v < 310249 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list97 v -
      557 * (RoughRecursion.eval FourthRough.oracle list97 (v/557) - FourthRough.oracle 556))
  rw [← sound97 cert v, ← sound97 cert (v/557), a98]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a99 : FourthRough.oracle 562 = 25237 := by rough_kernel_refl
theorem sound99 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q99 base v = RoughRecursion.eval FourthRough.oracle list99 v := by
  change (if v < 316969 then FourthRouted.oracle v else q98 base v - 563 * (q98 base (v/563) - 25237)) =
    (if v < 316969 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list98 v -
      563 * (RoughRecursion.eval FourthRough.oracle list98 (v/563) - FourthRough.oracle 562))
  rw [← sound98 cert v, ← sound98 cert (v/563), a99]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a100 : FourthRough.oracle 568 = 25800 := by rough_kernel_refl
theorem sound100 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q100 base v = RoughRecursion.eval FourthRough.oracle list100 v := by
  change (if v < 323761 then FourthRouted.oracle v else q99 base v - 569 * (q99 base (v/569) - 25800)) =
    (if v < 323761 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list99 v -
      569 * (RoughRecursion.eval FourthRough.oracle list99 (v/569) - FourthRough.oracle 568))
  rw [← sound99 cert v, ← sound99 cert (v/569), a100]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a101 : FourthRough.oracle 570 = 26369 := by rough_kernel_refl
theorem sound101 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q101 base v = RoughRecursion.eval FourthRough.oracle list101 v := by
  change (if v < 326041 then FourthRouted.oracle v else q100 base v - 571 * (q100 base (v/571) - 26369)) =
    (if v < 326041 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list100 v -
      571 * (RoughRecursion.eval FourthRough.oracle list100 (v/571) - FourthRough.oracle 570))
  rw [← sound100 cert v, ← sound100 cert (v/571), a101]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a102 : FourthRough.oracle 576 = 26940 := by rough_kernel_refl
theorem sound102 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q102 base v = RoughRecursion.eval FourthRough.oracle list102 v := by
  change (if v < 332929 then FourthRouted.oracle v else q101 base v - 577 * (q101 base (v/577) - 26940)) =
    (if v < 332929 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list101 v -
      577 * (RoughRecursion.eval FourthRough.oracle list101 (v/577) - FourthRough.oracle 576))
  rw [← sound101 cert v, ← sound101 cert (v/577), a102]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a103 : FourthRough.oracle 586 = 27517 := by rough_kernel_refl
theorem sound103 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q103 base v = RoughRecursion.eval FourthRough.oracle list103 v := by
  change (if v < 344569 then FourthRouted.oracle v else q102 base v - 587 * (q102 base (v/587) - 27517)) =
    (if v < 344569 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list102 v -
      587 * (RoughRecursion.eval FourthRough.oracle list102 (v/587) - FourthRough.oracle 586))
  rw [← sound102 cert v, ← sound102 cert (v/587), a103]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a104 : FourthRough.oracle 592 = 28104 := by rough_kernel_refl
theorem sound104 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q104 base v = RoughRecursion.eval FourthRough.oracle list104 v := by
  change (if v < 351649 then FourthRouted.oracle v else q103 base v - 593 * (q103 base (v/593) - 28104)) =
    (if v < 351649 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list103 v -
      593 * (RoughRecursion.eval FourthRough.oracle list103 (v/593) - FourthRough.oracle 592))
  rw [← sound103 cert v, ← sound103 cert (v/593), a104]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a105 : FourthRough.oracle 598 = 28697 := by rough_kernel_refl
theorem sound105 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q105 base v = RoughRecursion.eval FourthRough.oracle list105 v := by
  change (if v < 358801 then FourthRouted.oracle v else q104 base v - 599 * (q104 base (v/599) - 28697)) =
    (if v < 358801 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list104 v -
      599 * (RoughRecursion.eval FourthRough.oracle list104 (v/599) - FourthRough.oracle 598))
  rw [← sound104 cert v, ← sound104 cert (v/599), a105]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a106 : FourthRough.oracle 600 = 29296 := by rough_kernel_refl
theorem sound106 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q106 base v = RoughRecursion.eval FourthRough.oracle list106 v := by
  change (if v < 361201 then FourthRouted.oracle v else q105 base v - 601 * (q105 base (v/601) - 29296)) =
    (if v < 361201 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list105 v -
      601 * (RoughRecursion.eval FourthRough.oracle list105 (v/601) - FourthRough.oracle 600))
  rw [← sound105 cert v, ← sound105 cert (v/601), a106]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a107 : FourthRough.oracle 606 = 29897 := by rough_kernel_refl
theorem sound107 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q107 base v = RoughRecursion.eval FourthRough.oracle list107 v := by
  change (if v < 368449 then FourthRouted.oracle v else q106 base v - 607 * (q106 base (v/607) - 29897)) =
    (if v < 368449 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list106 v -
      607 * (RoughRecursion.eval FourthRough.oracle list106 (v/607) - FourthRough.oracle 606))
  rw [← sound106 cert v, ← sound106 cert (v/607), a107]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a108 : FourthRough.oracle 612 = 30504 := by rough_kernel_refl
theorem sound108 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q108 base v = RoughRecursion.eval FourthRough.oracle list108 v := by
  change (if v < 375769 then FourthRouted.oracle v else q107 base v - 613 * (q107 base (v/613) - 30504)) =
    (if v < 375769 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list107 v -
      613 * (RoughRecursion.eval FourthRough.oracle list107 (v/613) - FourthRough.oracle 612))
  rw [← sound107 cert v, ← sound107 cert (v/613), a108]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a109 : FourthRough.oracle 616 = 31117 := by rough_kernel_refl
theorem sound109 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q109 base v = RoughRecursion.eval FourthRough.oracle list109 v := by
  change (if v < 380689 then FourthRouted.oracle v else q108 base v - 617 * (q108 base (v/617) - 31117)) =
    (if v < 380689 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list108 v -
      617 * (RoughRecursion.eval FourthRough.oracle list108 (v/617) - FourthRough.oracle 616))
  rw [← sound108 cert v, ← sound108 cert (v/617), a109]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a110 : FourthRough.oracle 618 = 31734 := by rough_kernel_refl
theorem sound110 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q110 base v = RoughRecursion.eval FourthRough.oracle list110 v := by
  change (if v < 383161 then FourthRouted.oracle v else q109 base v - 619 * (q109 base (v/619) - 31734)) =
    (if v < 383161 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list109 v -
      619 * (RoughRecursion.eval FourthRough.oracle list109 (v/619) - FourthRough.oracle 618))
  rw [← sound109 cert v, ← sound109 cert (v/619), a110]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a111 : FourthRough.oracle 630 = 32353 := by rough_kernel_refl
theorem sound111 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q111 base v = RoughRecursion.eval FourthRough.oracle list111 v := by
  change (if v < 398161 then FourthRouted.oracle v else q110 base v - 631 * (q110 base (v/631) - 32353)) =
    (if v < 398161 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list110 v -
      631 * (RoughRecursion.eval FourthRough.oracle list110 (v/631) - FourthRough.oracle 630))
  rw [← sound110 cert v, ← sound110 cert (v/631), a111]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a112 : FourthRough.oracle 640 = 32984 := by rough_kernel_refl
theorem sound112 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q112 base v = RoughRecursion.eval FourthRough.oracle list112 v := by
  change (if v < 410881 then FourthRouted.oracle v else q111 base v - 641 * (q111 base (v/641) - 32984)) =
    (if v < 410881 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list111 v -
      641 * (RoughRecursion.eval FourthRough.oracle list111 (v/641) - FourthRough.oracle 640))
  rw [← sound111 cert v, ← sound111 cert (v/641), a112]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a113 : FourthRough.oracle 642 = 33625 := by rough_kernel_refl
theorem sound113 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q113 base v = RoughRecursion.eval FourthRough.oracle list113 v := by
  change (if v < 413449 then FourthRouted.oracle v else q112 base v - 643 * (q112 base (v/643) - 33625)) =
    (if v < 413449 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list112 v -
      643 * (RoughRecursion.eval FourthRough.oracle list112 (v/643) - FourthRough.oracle 642))
  rw [← sound112 cert v, ← sound112 cert (v/643), a113]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a114 : FourthRough.oracle 646 = 34268 := by rough_kernel_refl
theorem sound114 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q114 base v = RoughRecursion.eval FourthRough.oracle list114 v := by
  change (if v < 418609 then FourthRouted.oracle v else q113 base v - 647 * (q113 base (v/647) - 34268)) =
    (if v < 418609 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list113 v -
      647 * (RoughRecursion.eval FourthRough.oracle list113 (v/647) - FourthRough.oracle 646))
  rw [← sound113 cert v, ← sound113 cert (v/647), a114]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a115 : FourthRough.oracle 652 = 34915 := by rough_kernel_refl
theorem sound115 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q115 base v = RoughRecursion.eval FourthRough.oracle list115 v := by
  change (if v < 426409 then FourthRouted.oracle v else q114 base v - 653 * (q114 base (v/653) - 34915)) =
    (if v < 426409 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list114 v -
      653 * (RoughRecursion.eval FourthRough.oracle list114 (v/653) - FourthRough.oracle 652))
  rw [← sound114 cert v, ← sound114 cert (v/653), a115]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a116 : FourthRough.oracle 658 = 35568 := by rough_kernel_refl
theorem sound116 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q116 base v = RoughRecursion.eval FourthRough.oracle list116 v := by
  change (if v < 434281 then FourthRouted.oracle v else q115 base v - 659 * (q115 base (v/659) - 35568)) =
    (if v < 434281 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list115 v -
      659 * (RoughRecursion.eval FourthRough.oracle list115 (v/659) - FourthRough.oracle 658))
  rw [← sound115 cert v, ← sound115 cert (v/659), a116]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a117 : FourthRough.oracle 660 = 36227 := by rough_kernel_refl
theorem sound117 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q117 base v = RoughRecursion.eval FourthRough.oracle list117 v := by
  change (if v < 436921 then FourthRouted.oracle v else q116 base v - 661 * (q116 base (v/661) - 36227)) =
    (if v < 436921 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list116 v -
      661 * (RoughRecursion.eval FourthRough.oracle list116 (v/661) - FourthRough.oracle 660))
  rw [← sound116 cert v, ← sound116 cert (v/661), a117]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a118 : FourthRough.oracle 672 = 36888 := by rough_kernel_refl
theorem sound118 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q118 base v = RoughRecursion.eval FourthRough.oracle list118 v := by
  change (if v < 452929 then FourthRouted.oracle v else q117 base v - 673 * (q117 base (v/673) - 36888)) =
    (if v < 452929 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list117 v -
      673 * (RoughRecursion.eval FourthRough.oracle list117 (v/673) - FourthRough.oracle 672))
  rw [← sound117 cert v, ← sound117 cert (v/673), a118]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a119 : FourthRough.oracle 676 = 37561 := by rough_kernel_refl
theorem sound119 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q119 base v = RoughRecursion.eval FourthRough.oracle list119 v := by
  change (if v < 458329 then FourthRouted.oracle v else q118 base v - 677 * (q118 base (v/677) - 37561)) =
    (if v < 458329 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list118 v -
      677 * (RoughRecursion.eval FourthRough.oracle list118 (v/677) - FourthRough.oracle 676))
  rw [← sound118 cert v, ← sound118 cert (v/677), a119]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a120 : FourthRough.oracle 682 = 38238 := by rough_kernel_refl
theorem sound120 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q120 base v = RoughRecursion.eval FourthRough.oracle list120 v := by
  change (if v < 466489 then FourthRouted.oracle v else q119 base v - 683 * (q119 base (v/683) - 38238)) =
    (if v < 466489 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list119 v -
      683 * (RoughRecursion.eval FourthRough.oracle list119 (v/683) - FourthRough.oracle 682))
  rw [← sound119 cert v, ← sound119 cert (v/683), a120]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a121 : FourthRough.oracle 690 = 38921 := by rough_kernel_refl
theorem sound121 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q121 base v = RoughRecursion.eval FourthRough.oracle list121 v := by
  change (if v < 477481 then FourthRouted.oracle v else q120 base v - 691 * (q120 base (v/691) - 38921)) =
    (if v < 477481 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list120 v -
      691 * (RoughRecursion.eval FourthRough.oracle list120 (v/691) - FourthRough.oracle 690))
  rw [← sound120 cert v, ← sound120 cert (v/691), a121]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a122 : FourthRough.oracle 700 = 39612 := by rough_kernel_refl
theorem sound122 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q122 base v = RoughRecursion.eval FourthRough.oracle list122 v := by
  change (if v < 491401 then FourthRouted.oracle v else q121 base v - 701 * (q121 base (v/701) - 39612)) =
    (if v < 491401 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list121 v -
      701 * (RoughRecursion.eval FourthRough.oracle list121 (v/701) - FourthRough.oracle 700))
  rw [← sound121 cert v, ← sound121 cert (v/701), a122]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a123 : FourthRough.oracle 708 = 40313 := by rough_kernel_refl
theorem sound123 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q123 base v = RoughRecursion.eval FourthRough.oracle list123 v := by
  change (if v < 502681 then FourthRouted.oracle v else q122 base v - 709 * (q122 base (v/709) - 40313)) =
    (if v < 502681 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list122 v -
      709 * (RoughRecursion.eval FourthRough.oracle list122 (v/709) - FourthRough.oracle 708))
  rw [← sound122 cert v, ← sound122 cert (v/709), a123]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a124 : FourthRough.oracle 718 = 41022 := by rough_kernel_refl
theorem sound124 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q124 base v = RoughRecursion.eval FourthRough.oracle list124 v := by
  change (if v < 516961 then FourthRouted.oracle v else q123 base v - 719 * (q123 base (v/719) - 41022)) =
    (if v < 516961 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list123 v -
      719 * (RoughRecursion.eval FourthRough.oracle list123 (v/719) - FourthRough.oracle 718))
  rw [← sound123 cert v, ← sound123 cert (v/719), a124]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a125 : FourthRough.oracle 726 = 41741 := by rough_kernel_refl
theorem sound125 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q125 base v = RoughRecursion.eval FourthRough.oracle list125 v := by
  change (if v < 528529 then FourthRouted.oracle v else q124 base v - 727 * (q124 base (v/727) - 41741)) =
    (if v < 528529 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list124 v -
      727 * (RoughRecursion.eval FourthRough.oracle list124 (v/727) - FourthRough.oracle 726))
  rw [← sound124 cert v, ← sound124 cert (v/727), a125]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a126 : FourthRough.oracle 732 = 42468 := by rough_kernel_refl
theorem sound126 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q126 base v = RoughRecursion.eval FourthRough.oracle list126 v := by
  change (if v < 537289 then FourthRouted.oracle v else q125 base v - 733 * (q125 base (v/733) - 42468)) =
    (if v < 537289 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list125 v -
      733 * (RoughRecursion.eval FourthRough.oracle list125 (v/733) - FourthRough.oracle 732))
  rw [← sound125 cert v, ← sound125 cert (v/733), a126]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a127 : FourthRough.oracle 738 = 43201 := by rough_kernel_refl
theorem sound127 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q127 base v = RoughRecursion.eval FourthRough.oracle list127 v := by
  change (if v < 546121 then FourthRouted.oracle v else q126 base v - 739 * (q126 base (v/739) - 43201)) =
    (if v < 546121 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list126 v -
      739 * (RoughRecursion.eval FourthRough.oracle list126 (v/739) - FourthRough.oracle 738))
  rw [← sound126 cert v, ← sound126 cert (v/739), a127]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a128 : FourthRough.oracle 742 = 43940 := by rough_kernel_refl
theorem sound128 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q128 base v = RoughRecursion.eval FourthRough.oracle list128 v := by
  change (if v < 552049 then FourthRouted.oracle v else q127 base v - 743 * (q127 base (v/743) - 43940)) =
    (if v < 552049 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list127 v -
      743 * (RoughRecursion.eval FourthRough.oracle list127 (v/743) - FourthRough.oracle 742))
  rw [← sound127 cert v, ← sound127 cert (v/743), a128]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a129 : FourthRough.oracle 750 = 44683 := by rough_kernel_refl
theorem sound129 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q129 base v = RoughRecursion.eval FourthRough.oracle list129 v := by
  change (if v < 564001 then FourthRouted.oracle v else q128 base v - 751 * (q128 base (v/751) - 44683)) =
    (if v < 564001 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list128 v -
      751 * (RoughRecursion.eval FourthRough.oracle list128 (v/751) - FourthRough.oracle 750))
  rw [← sound128 cert v, ← sound128 cert (v/751), a129]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a130 : FourthRough.oracle 756 = 45434 := by rough_kernel_refl
theorem sound130 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q130 base v = RoughRecursion.eval FourthRough.oracle list130 v := by
  change (if v < 573049 then FourthRouted.oracle v else q129 base v - 757 * (q129 base (v/757) - 45434)) =
    (if v < 573049 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list129 v -
      757 * (RoughRecursion.eval FourthRough.oracle list129 (v/757) - FourthRough.oracle 756))
  rw [← sound129 cert v, ← sound129 cert (v/757), a130]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a131 : FourthRough.oracle 760 = 46191 := by rough_kernel_refl
theorem sound131 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q131 base v = RoughRecursion.eval FourthRough.oracle list131 v := by
  change (if v < 579121 then FourthRouted.oracle v else q130 base v - 761 * (q130 base (v/761) - 46191)) =
    (if v < 579121 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list130 v -
      761 * (RoughRecursion.eval FourthRough.oracle list130 (v/761) - FourthRough.oracle 760))
  rw [← sound130 cert v, ← sound130 cert (v/761), a131]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a132 : FourthRough.oracle 768 = 46952 := by rough_kernel_refl
theorem sound132 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q132 base v = RoughRecursion.eval FourthRough.oracle list132 v := by
  change (if v < 591361 then FourthRouted.oracle v else q131 base v - 769 * (q131 base (v/769) - 46952)) =
    (if v < 591361 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list131 v -
      769 * (RoughRecursion.eval FourthRough.oracle list131 (v/769) - FourthRough.oracle 768))
  rw [← sound131 cert v, ← sound131 cert (v/769), a132]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a133 : FourthRough.oracle 772 = 47721 := by rough_kernel_refl
theorem sound133 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q133 base v = RoughRecursion.eval FourthRough.oracle list133 v := by
  change (if v < 597529 then FourthRouted.oracle v else q132 base v - 773 * (q132 base (v/773) - 47721)) =
    (if v < 597529 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list132 v -
      773 * (RoughRecursion.eval FourthRough.oracle list132 (v/773) - FourthRough.oracle 772))
  rw [← sound132 cert v, ← sound132 cert (v/773), a133]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a134 : FourthRough.oracle 786 = 48494 := by rough_kernel_refl
theorem sound134 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q134 base v = RoughRecursion.eval FourthRough.oracle list134 v := by
  change (if v < 619369 then FourthRouted.oracle v else q133 base v - 787 * (q133 base (v/787) - 48494)) =
    (if v < 619369 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list133 v -
      787 * (RoughRecursion.eval FourthRough.oracle list133 (v/787) - FourthRough.oracle 786))
  rw [← sound133 cert v, ← sound133 cert (v/787), a134]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a135 : FourthRough.oracle 796 = 49281 := by rough_kernel_refl
theorem sound135 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q135 base v = RoughRecursion.eval FourthRough.oracle list135 v := by
  change (if v < 635209 then FourthRouted.oracle v else q134 base v - 797 * (q134 base (v/797) - 49281)) =
    (if v < 635209 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list134 v -
      797 * (RoughRecursion.eval FourthRough.oracle list134 (v/797) - FourthRough.oracle 796))
  rw [← sound134 cert v, ← sound134 cert (v/797), a135]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a136 : FourthRough.oracle 808 = 50078 := by rough_kernel_refl
theorem sound136 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q136 base v = RoughRecursion.eval FourthRough.oracle list136 v := by
  change (if v < 654481 then FourthRouted.oracle v else q135 base v - 809 * (q135 base (v/809) - 50078)) =
    (if v < 654481 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list135 v -
      809 * (RoughRecursion.eval FourthRough.oracle list135 (v/809) - FourthRough.oracle 808))
  rw [← sound135 cert v, ← sound135 cert (v/809), a136]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a137 : FourthRough.oracle 810 = 50887 := by rough_kernel_refl
theorem sound137 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q137 base v = RoughRecursion.eval FourthRough.oracle list137 v := by
  change (if v < 657721 then FourthRouted.oracle v else q136 base v - 811 * (q136 base (v/811) - 50887)) =
    (if v < 657721 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list136 v -
      811 * (RoughRecursion.eval FourthRough.oracle list136 (v/811) - FourthRough.oracle 810))
  rw [← sound136 cert v, ← sound136 cert (v/811), a137]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a138 : FourthRough.oracle 820 = 51698 := by rough_kernel_refl
theorem sound138 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q138 base v = RoughRecursion.eval FourthRough.oracle list138 v := by
  change (if v < 674041 then FourthRouted.oracle v else q137 base v - 821 * (q137 base (v/821) - 51698)) =
    (if v < 674041 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list137 v -
      821 * (RoughRecursion.eval FourthRough.oracle list137 (v/821) - FourthRough.oracle 820))
  rw [← sound137 cert v, ← sound137 cert (v/821), a138]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a139 : FourthRough.oracle 822 = 52519 := by rough_kernel_refl
theorem sound139 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q139 base v = RoughRecursion.eval FourthRough.oracle list139 v := by
  change (if v < 677329 then FourthRouted.oracle v else q138 base v - 823 * (q138 base (v/823) - 52519)) =
    (if v < 677329 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list138 v -
      823 * (RoughRecursion.eval FourthRough.oracle list138 (v/823) - FourthRough.oracle 822))
  rw [← sound138 cert v, ← sound138 cert (v/823), a139]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a140 : FourthRough.oracle 826 = 53342 := by rough_kernel_refl
theorem sound140 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q140 base v = RoughRecursion.eval FourthRough.oracle list140 v := by
  change (if v < 683929 then FourthRouted.oracle v else q139 base v - 827 * (q139 base (v/827) - 53342)) =
    (if v < 683929 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list139 v -
      827 * (RoughRecursion.eval FourthRough.oracle list139 (v/827) - FourthRough.oracle 826))
  rw [← sound139 cert v, ← sound139 cert (v/827), a140]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a141 : FourthRough.oracle 828 = 54169 := by rough_kernel_refl
theorem sound141 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q141 base v = RoughRecursion.eval FourthRough.oracle list141 v := by
  change (if v < 687241 then FourthRouted.oracle v else q140 base v - 829 * (q140 base (v/829) - 54169)) =
    (if v < 687241 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list140 v -
      829 * (RoughRecursion.eval FourthRough.oracle list140 (v/829) - FourthRough.oracle 828))
  rw [← sound140 cert v, ← sound140 cert (v/829), a141]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a142 : FourthRough.oracle 838 = 54998 := by rough_kernel_refl
theorem sound142 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q142 base v = RoughRecursion.eval FourthRough.oracle list142 v := by
  change (if v < 703921 then FourthRouted.oracle v else q141 base v - 839 * (q141 base (v/839) - 54998)) =
    (if v < 703921 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list141 v -
      839 * (RoughRecursion.eval FourthRough.oracle list141 (v/839) - FourthRough.oracle 838))
  rw [← sound141 cert v, ← sound141 cert (v/839), a142]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a143 : FourthRough.oracle 852 = 55837 := by rough_kernel_refl
theorem sound143 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q143 base v = RoughRecursion.eval FourthRough.oracle list143 v := by
  change (if v < 727609 then FourthRouted.oracle v else q142 base v - 853 * (q142 base (v/853) - 55837)) =
    (if v < 727609 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list142 v -
      853 * (RoughRecursion.eval FourthRough.oracle list142 (v/853) - FourthRough.oracle 852))
  rw [← sound142 cert v, ← sound142 cert (v/853), a143]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a144 : FourthRough.oracle 856 = 56690 := by rough_kernel_refl
theorem sound144 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q144 base v = RoughRecursion.eval FourthRough.oracle list144 v := by
  change (if v < 734449 then FourthRouted.oracle v else q143 base v - 857 * (q143 base (v/857) - 56690)) =
    (if v < 734449 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list143 v -
      857 * (RoughRecursion.eval FourthRough.oracle list143 (v/857) - FourthRough.oracle 856))
  rw [← sound143 cert v, ← sound143 cert (v/857), a144]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a145 : FourthRough.oracle 858 = 57547 := by rough_kernel_refl
theorem sound145 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q145 base v = RoughRecursion.eval FourthRough.oracle list145 v := by
  change (if v < 737881 then FourthRouted.oracle v else q144 base v - 859 * (q144 base (v/859) - 57547)) =
    (if v < 737881 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list144 v -
      859 * (RoughRecursion.eval FourthRough.oracle list144 (v/859) - FourthRough.oracle 858))
  rw [← sound144 cert v, ← sound144 cert (v/859), a145]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a146 : FourthRough.oracle 862 = 58406 := by rough_kernel_refl
theorem sound146 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q146 base v = RoughRecursion.eval FourthRough.oracle list146 v := by
  change (if v < 744769 then FourthRouted.oracle v else q145 base v - 863 * (q145 base (v/863) - 58406)) =
    (if v < 744769 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list145 v -
      863 * (RoughRecursion.eval FourthRough.oracle list145 (v/863) - FourthRough.oracle 862))
  rw [← sound145 cert v, ← sound145 cert (v/863), a146]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a147 : FourthRough.oracle 876 = 59269 := by rough_kernel_refl
theorem sound147 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q147 base v = RoughRecursion.eval FourthRough.oracle list147 v := by
  change (if v < 769129 then FourthRouted.oracle v else q146 base v - 877 * (q146 base (v/877) - 59269)) =
    (if v < 769129 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list146 v -
      877 * (RoughRecursion.eval FourthRough.oracle list146 (v/877) - FourthRough.oracle 876))
  rw [← sound146 cert v, ← sound146 cert (v/877), a147]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a148 : FourthRough.oracle 880 = 60146 := by rough_kernel_refl
theorem sound148 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q148 base v = RoughRecursion.eval FourthRough.oracle list148 v := by
  change (if v < 776161 then FourthRouted.oracle v else q147 base v - 881 * (q147 base (v/881) - 60146)) =
    (if v < 776161 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list147 v -
      881 * (RoughRecursion.eval FourthRough.oracle list147 (v/881) - FourthRough.oracle 880))
  rw [← sound147 cert v, ← sound147 cert (v/881), a148]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a149 : FourthRough.oracle 882 = 61027 := by rough_kernel_refl
theorem sound149 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q149 base v = RoughRecursion.eval FourthRough.oracle list149 v := by
  change (if v < 779689 then FourthRouted.oracle v else q148 base v - 883 * (q148 base (v/883) - 61027)) =
    (if v < 779689 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list148 v -
      883 * (RoughRecursion.eval FourthRough.oracle list148 (v/883) - FourthRough.oracle 882))
  rw [← sound148 cert v, ← sound148 cert (v/883), a149]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a150 : FourthRough.oracle 886 = 61910 := by rough_kernel_refl
theorem sound150 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q150 base v = RoughRecursion.eval FourthRough.oracle list150 v := by
  change (if v < 786769 then FourthRouted.oracle v else q149 base v - 887 * (q149 base (v/887) - 61910)) =
    (if v < 786769 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list149 v -
      887 * (RoughRecursion.eval FourthRough.oracle list149 (v/887) - FourthRough.oracle 886))
  rw [← sound149 cert v, ← sound149 cert (v/887), a150]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a151 : FourthRough.oracle 906 = 62797 := by rough_kernel_refl
theorem sound151 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q151 base v = RoughRecursion.eval FourthRough.oracle list151 v := by
  change (if v < 822649 then FourthRouted.oracle v else q150 base v - 907 * (q150 base (v/907) - 62797)) =
    (if v < 822649 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list150 v -
      907 * (RoughRecursion.eval FourthRough.oracle list150 (v/907) - FourthRough.oracle 906))
  rw [← sound150 cert v, ← sound150 cert (v/907), a151]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a152 : FourthRough.oracle 910 = 63704 := by rough_kernel_refl
theorem sound152 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q152 base v = RoughRecursion.eval FourthRough.oracle list152 v := by
  change (if v < 829921 then FourthRouted.oracle v else q151 base v - 911 * (q151 base (v/911) - 63704)) =
    (if v < 829921 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list151 v -
      911 * (RoughRecursion.eval FourthRough.oracle list151 (v/911) - FourthRough.oracle 910))
  rw [← sound151 cert v, ← sound151 cert (v/911), a152]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a153 : FourthRough.oracle 918 = 64615 := by rough_kernel_refl
theorem sound153 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q153 base v = RoughRecursion.eval FourthRough.oracle list153 v := by
  change (if v < 844561 then FourthRouted.oracle v else q152 base v - 919 * (q152 base (v/919) - 64615)) =
    (if v < 844561 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list152 v -
      919 * (RoughRecursion.eval FourthRough.oracle list152 (v/919) - FourthRough.oracle 918))
  rw [← sound152 cert v, ← sound152 cert (v/919), a153]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a154 : FourthRough.oracle 928 = 65534 := by rough_kernel_refl
theorem sound154 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q154 base v = RoughRecursion.eval FourthRough.oracle list154 v := by
  change (if v < 863041 then FourthRouted.oracle v else q153 base v - 929 * (q153 base (v/929) - 65534)) =
    (if v < 863041 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list153 v -
      929 * (RoughRecursion.eval FourthRough.oracle list153 (v/929) - FourthRough.oracle 928))
  rw [← sound153 cert v, ← sound153 cert (v/929), a154]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a155 : FourthRough.oracle 936 = 66463 := by rough_kernel_refl
theorem sound155 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q155 base v = RoughRecursion.eval FourthRough.oracle list155 v := by
  change (if v < 877969 then FourthRouted.oracle v else q154 base v - 937 * (q154 base (v/937) - 66463)) =
    (if v < 877969 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list154 v -
      937 * (RoughRecursion.eval FourthRough.oracle list154 (v/937) - FourthRough.oracle 936))
  rw [← sound154 cert v, ← sound154 cert (v/937), a155]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a156 : FourthRough.oracle 940 = 67400 := by rough_kernel_refl
theorem sound156 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q156 base v = RoughRecursion.eval FourthRough.oracle list156 v := by
  change (if v < 885481 then FourthRouted.oracle v else q155 base v - 941 * (q155 base (v/941) - 67400)) =
    (if v < 885481 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list155 v -
      941 * (RoughRecursion.eval FourthRough.oracle list155 (v/941) - FourthRough.oracle 940))
  rw [← sound155 cert v, ← sound155 cert (v/941), a156]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a157 : FourthRough.oracle 946 = 68341 := by rough_kernel_refl
theorem sound157 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q157 base v = RoughRecursion.eval FourthRough.oracle list157 v := by
  change (if v < 896809 then FourthRouted.oracle v else q156 base v - 947 * (q156 base (v/947) - 68341)) =
    (if v < 896809 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list156 v -
      947 * (RoughRecursion.eval FourthRough.oracle list156 (v/947) - FourthRough.oracle 946))
  rw [← sound156 cert v, ← sound156 cert (v/947), a157]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a158 : FourthRough.oracle 952 = 69288 := by rough_kernel_refl
theorem sound158 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q158 base v = RoughRecursion.eval FourthRough.oracle list158 v := by
  change (if v < 908209 then FourthRouted.oracle v else q157 base v - 953 * (q157 base (v/953) - 69288)) =
    (if v < 908209 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list157 v -
      953 * (RoughRecursion.eval FourthRough.oracle list157 (v/953) - FourthRough.oracle 952))
  rw [← sound157 cert v, ← sound157 cert (v/953), a158]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a159 : FourthRough.oracle 966 = 70241 := by rough_kernel_refl
theorem sound159 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q159 base v = RoughRecursion.eval FourthRough.oracle list159 v := by
  change (if v < 935089 then FourthRouted.oracle v else q158 base v - 967 * (q158 base (v/967) - 70241)) =
    (if v < 935089 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list158 v -
      967 * (RoughRecursion.eval FourthRough.oracle list158 (v/967) - FourthRough.oracle 966))
  rw [← sound158 cert v, ← sound158 cert (v/967), a159]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a160 : FourthRough.oracle 970 = 71208 := by rough_kernel_refl
theorem sound160 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q160 base v = RoughRecursion.eval FourthRough.oracle list160 v := by
  change (if v < 942841 then FourthRouted.oracle v else q159 base v - 971 * (q159 base (v/971) - 71208)) =
    (if v < 942841 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list159 v -
      971 * (RoughRecursion.eval FourthRough.oracle list159 (v/971) - FourthRough.oracle 970))
  rw [← sound159 cert v, ← sound159 cert (v/971), a160]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a161 : FourthRough.oracle 976 = 72179 := by rough_kernel_refl
theorem sound161 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q161 base v = RoughRecursion.eval FourthRough.oracle list161 v := by
  change (if v < 954529 then FourthRouted.oracle v else q160 base v - 977 * (q160 base (v/977) - 72179)) =
    (if v < 954529 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list160 v -
      977 * (RoughRecursion.eval FourthRough.oracle list160 (v/977) - FourthRough.oracle 976))
  rw [← sound160 cert v, ← sound160 cert (v/977), a161]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a162 : FourthRough.oracle 982 = 73156 := by rough_kernel_refl
theorem sound162 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q162 base v = RoughRecursion.eval FourthRough.oracle list162 v := by
  change (if v < 966289 then FourthRouted.oracle v else q161 base v - 983 * (q161 base (v/983) - 73156)) =
    (if v < 966289 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list161 v -
      983 * (RoughRecursion.eval FourthRough.oracle list161 (v/983) - FourthRough.oracle 982))
  rw [← sound161 cert v, ← sound161 cert (v/983), a162]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a163 : FourthRough.oracle 990 = 74139 := by rough_kernel_refl
theorem sound163 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q163 base v = RoughRecursion.eval FourthRough.oracle list163 v := by
  change (if v < 982081 then FourthRouted.oracle v else q162 base v - 991 * (q162 base (v/991) - 74139)) =
    (if v < 982081 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list162 v -
      991 * (RoughRecursion.eval FourthRough.oracle list162 (v/991) - FourthRough.oracle 990))
  rw [← sound162 cert v, ← sound162 cert (v/991), a163]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a164 : FourthRough.oracle 996 = 75130 := by rough_kernel_refl
theorem sound164 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q164 base v = RoughRecursion.eval FourthRough.oracle list164 v := by
  change (if v < 994009 then FourthRouted.oracle v else q163 base v - 997 * (q163 base (v/997) - 75130)) =
    (if v < 994009 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list163 v -
      997 * (RoughRecursion.eval FourthRough.oracle list163 (v/997) - FourthRough.oracle 996))
  rw [← sound163 cert v, ← sound163 cert (v/997), a164]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a165 : FourthRough.oracle 1008 = 76127 := by rough_kernel_refl
theorem sound165 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q165 base v = RoughRecursion.eval FourthRough.oracle list165 v := by
  change (if v < 1018081 then FourthRouted.oracle v else q164 base v - 1009 * (q164 base (v/1009) - 76127)) =
    (if v < 1018081 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list164 v -
      1009 * (RoughRecursion.eval FourthRough.oracle list164 (v/1009) - FourthRough.oracle 1008))
  rw [← sound164 cert v, ← sound164 cert (v/1009), a165]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a166 : FourthRough.oracle 1012 = 77136 := by rough_kernel_refl
theorem sound166 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q166 base v = RoughRecursion.eval FourthRough.oracle list166 v := by
  change (if v < 1026169 then FourthRouted.oracle v else q165 base v - 1013 * (q165 base (v/1013) - 77136)) =
    (if v < 1026169 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list165 v -
      1013 * (RoughRecursion.eval FourthRough.oracle list165 (v/1013) - FourthRough.oracle 1012))
  rw [← sound165 cert v, ← sound165 cert (v/1013), a166]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a167 : FourthRough.oracle 1018 = 78149 := by rough_kernel_refl
theorem sound167 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q167 base v = RoughRecursion.eval FourthRough.oracle list167 v := by
  change (if v < 1038361 then FourthRouted.oracle v else q166 base v - 1019 * (q166 base (v/1019) - 78149)) =
    (if v < 1038361 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list166 v -
      1019 * (RoughRecursion.eval FourthRough.oracle list166 (v/1019) - FourthRough.oracle 1018))
  rw [← sound166 cert v, ← sound166 cert (v/1019), a167]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a168 : FourthRough.oracle 1020 = 79168 := by rough_kernel_refl
theorem sound168 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q168 base v = RoughRecursion.eval FourthRough.oracle list168 v := by
  change (if v < 1042441 then FourthRouted.oracle v else q167 base v - 1021 * (q167 base (v/1021) - 79168)) =
    (if v < 1042441 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list167 v -
      1021 * (RoughRecursion.eval FourthRough.oracle list167 (v/1021) - FourthRough.oracle 1020))
  rw [← sound167 cert v, ← sound167 cert (v/1021), a168]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a169 : FourthRough.oracle 1030 = 80189 := by rough_kernel_refl
theorem sound169 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q169 base v = RoughRecursion.eval FourthRough.oracle list169 v := by
  change (if v < 1062961 then FourthRouted.oracle v else q168 base v - 1031 * (q168 base (v/1031) - 80189)) =
    (if v < 1062961 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list168 v -
      1031 * (RoughRecursion.eval FourthRough.oracle list168 (v/1031) - FourthRough.oracle 1030))
  rw [← sound168 cert v, ← sound168 cert (v/1031), a169]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a170 : FourthRough.oracle 1032 = 81220 := by rough_kernel_refl
theorem sound170 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q170 base v = RoughRecursion.eval FourthRough.oracle list170 v := by
  change (if v < 1067089 then FourthRouted.oracle v else q169 base v - 1033 * (q169 base (v/1033) - 81220)) =
    (if v < 1067089 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list169 v -
      1033 * (RoughRecursion.eval FourthRough.oracle list169 (v/1033) - FourthRough.oracle 1032))
  rw [← sound169 cert v, ← sound169 cert (v/1033), a170]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a171 : FourthRough.oracle 1038 = 82253 := by rough_kernel_refl
theorem sound171 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q171 base v = RoughRecursion.eval FourthRough.oracle list171 v := by
  change (if v < 1079521 then FourthRouted.oracle v else q170 base v - 1039 * (q170 base (v/1039) - 82253)) =
    (if v < 1079521 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list170 v -
      1039 * (RoughRecursion.eval FourthRough.oracle list170 (v/1039) - FourthRough.oracle 1038))
  rw [← sound170 cert v, ← sound170 cert (v/1039), a171]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a172 : FourthRough.oracle 1048 = 83292 := by rough_kernel_refl
theorem sound172 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q172 base v = RoughRecursion.eval FourthRough.oracle list172 v := by
  change (if v < 1100401 then FourthRouted.oracle v else q171 base v - 1049 * (q171 base (v/1049) - 83292)) =
    (if v < 1100401 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list171 v -
      1049 * (RoughRecursion.eval FourthRough.oracle list171 (v/1049) - FourthRough.oracle 1048))
  rw [← sound171 cert v, ← sound171 cert (v/1049), a172]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a173 : FourthRough.oracle 1050 = 84341 := by rough_kernel_refl
theorem sound173 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q173 base v = RoughRecursion.eval FourthRough.oracle list173 v := by
  change (if v < 1104601 then FourthRouted.oracle v else q172 base v - 1051 * (q172 base (v/1051) - 84341)) =
    (if v < 1104601 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list172 v -
      1051 * (RoughRecursion.eval FourthRough.oracle list172 (v/1051) - FourthRough.oracle 1050))
  rw [← sound172 cert v, ← sound172 cert (v/1051), a173]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a174 : FourthRough.oracle 1060 = 85392 := by rough_kernel_refl
theorem sound174 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q174 base v = RoughRecursion.eval FourthRough.oracle list174 v := by
  change (if v < 1125721 then FourthRouted.oracle v else q173 base v - 1061 * (q173 base (v/1061) - 85392)) =
    (if v < 1125721 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list173 v -
      1061 * (RoughRecursion.eval FourthRough.oracle list173 (v/1061) - FourthRough.oracle 1060))
  rw [← sound173 cert v, ← sound173 cert (v/1061), a174]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a175 : FourthRough.oracle 1062 = 86453 := by rough_kernel_refl
theorem sound175 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q175 base v = RoughRecursion.eval FourthRough.oracle list175 v := by
  change (if v < 1129969 then FourthRouted.oracle v else q174 base v - 1063 * (q174 base (v/1063) - 86453)) =
    (if v < 1129969 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list174 v -
      1063 * (RoughRecursion.eval FourthRough.oracle list174 (v/1063) - FourthRough.oracle 1062))
  rw [← sound174 cert v, ← sound174 cert (v/1063), a175]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a176 : FourthRough.oracle 1068 = 87516 := by rough_kernel_refl
theorem sound176 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q176 base v = RoughRecursion.eval FourthRough.oracle list176 v := by
  change (if v < 1142761 then FourthRouted.oracle v else q175 base v - 1069 * (q175 base (v/1069) - 87516)) =
    (if v < 1142761 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list175 v -
      1069 * (RoughRecursion.eval FourthRough.oracle list175 (v/1069) - FourthRough.oracle 1068))
  rw [← sound175 cert v, ← sound175 cert (v/1069), a176]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a177 : FourthRough.oracle 1086 = 88585 := by rough_kernel_refl
theorem sound177 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q177 base v = RoughRecursion.eval FourthRough.oracle list177 v := by
  change (if v < 1181569 then FourthRouted.oracle v else q176 base v - 1087 * (q176 base (v/1087) - 88585)) =
    (if v < 1181569 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list176 v -
      1087 * (RoughRecursion.eval FourthRough.oracle list176 (v/1087) - FourthRough.oracle 1086))
  rw [← sound176 cert v, ← sound176 cert (v/1087), a177]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a178 : FourthRough.oracle 1090 = 89672 := by rough_kernel_refl
theorem sound178 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q178 base v = RoughRecursion.eval FourthRough.oracle list178 v := by
  change (if v < 1190281 then FourthRouted.oracle v else q177 base v - 1091 * (q177 base (v/1091) - 89672)) =
    (if v < 1190281 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list177 v -
      1091 * (RoughRecursion.eval FourthRough.oracle list177 (v/1091) - FourthRough.oracle 1090))
  rw [← sound177 cert v, ← sound177 cert (v/1091), a178]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a179 : FourthRough.oracle 1092 = 90763 := by rough_kernel_refl
theorem sound179 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q179 base v = RoughRecursion.eval FourthRough.oracle list179 v := by
  change (if v < 1194649 then FourthRouted.oracle v else q178 base v - 1093 * (q178 base (v/1093) - 90763)) =
    (if v < 1194649 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list178 v -
      1093 * (RoughRecursion.eval FourthRough.oracle list178 (v/1093) - FourthRough.oracle 1092))
  rw [← sound178 cert v, ← sound178 cert (v/1093), a179]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a180 : FourthRough.oracle 1096 = 91856 := by rough_kernel_refl
theorem sound180 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q180 base v = RoughRecursion.eval FourthRough.oracle list180 v := by
  change (if v < 1203409 then FourthRouted.oracle v else q179 base v - 1097 * (q179 base (v/1097) - 91856)) =
    (if v < 1203409 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list179 v -
      1097 * (RoughRecursion.eval FourthRough.oracle list179 (v/1097) - FourthRough.oracle 1096))
  rw [← sound179 cert v, ← sound179 cert (v/1097), a180]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

private theorem a181 : FourthRough.oracle 1102 = 92953 := by rough_kernel_refl
theorem sound181 {base : ℕ → ℕ} (cert : ∀ x, base x = RoughRecursion.wheel x) (v : ℕ) :
    q181 base v = RoughRecursion.eval FourthRough.oracle list181 v := by
  change (if v < 1216609 then FourthRouted.oracle v else q180 base v - 1103 * (q180 base (v/1103) - 92953)) =
    (if v < 1216609 then FourthRough.oracle v else RoughRecursion.eval FourthRough.oracle list180 v -
      1103 * (RoughRecursion.eval FourthRough.oracle list180 (v/1103) - FourthRough.oracle 1102))
  rw [← sound180 cert v, ← sound180 cert (v/1103), a181]
  split
  next small => exact congrFun FourthRouted.oracle_eq v
  next large => rfl

#print axioms sound181

end OMA.S_mo_212985.FourthSpecialized
