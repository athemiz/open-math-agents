import FifthRoughLevels

set_option maxRecDepth 160000
set_option maxHeartbeats 0

namespace OMA.S_mo_212985.FifthRough

open RoughRecursion

theorem sound0 (v : ℕ) : q0 v = eval read l0 v := fastWheel_eq v

private theorem prefix1 : read 10 = 17 := by fourth_kernel_rfl

theorem sound1 (v : ℕ) : q1 v = eval read l1 v := by
  change (if v < 121 then read v else q0 v - 11 * (q0 (v / 11) - 17)) =
    (if v < 121 then read v else eval read l0 v - 11 * (eval read l0 (v / 11) - read 10))
  rw [← sound0 v, ← sound0 (v / 11), prefix1]

theorem step1 {a b total : ℕ} (lhs : q0 1865955979 = a) (rhs : q0 (1865955979 / 11) = b)
    (value : a - 11 * (b - 17) = total) : q1 1865955979 = total := by
  simpa only [q1, if_neg (by decide : ¬ 1865955979 < 121), lhs, rhs] using value

private theorem prefix2 : read 12 = 28 := by fourth_kernel_rfl

theorem sound2 (v : ℕ) : q2 v = eval read l2 v := by
  change (if v < 169 then read v else q1 v - 13 * (q1 (v / 13) - 28)) =
    (if v < 169 then read v else eval read l1 v - 13 * (eval read l1 (v / 13) - read 12))
  rw [← sound1 v, ← sound1 (v / 13), prefix2]

theorem step2 {a b total : ℕ} (lhs : q1 1865955979 = a) (rhs : q1 (1865955979 / 13) = b)
    (value : a - 13 * (b - 28) = total) : q2 1865955979 = total := by
  simpa only [q2, if_neg (by decide : ¬ 1865955979 < 169), lhs, rhs] using value

private theorem prefix3 : read 16 = 41 := by fourth_kernel_rfl

theorem sound3 (v : ℕ) : q3 v = eval read l3 v := by
  change (if v < 289 then read v else q2 v - 17 * (q2 (v / 17) - 41)) =
    (if v < 289 then read v else eval read l2 v - 17 * (eval read l2 (v / 17) - read 16))
  rw [← sound2 v, ← sound2 (v / 17), prefix3]

theorem step3 {a b total : ℕ} (lhs : q2 1865955979 = a) (rhs : q2 (1865955979 / 17) = b)
    (value : a - 17 * (b - 41) = total) : q3 1865955979 = total := by
  simpa only [q3, if_neg (by decide : ¬ 1865955979 < 289), lhs, rhs] using value

private theorem prefix4 : read 18 = 58 := by fourth_kernel_rfl

theorem sound4 (v : ℕ) : q4 v = eval read l4 v := by
  change (if v < 361 then read v else q3 v - 19 * (q3 (v / 19) - 58)) =
    (if v < 361 then read v else eval read l3 v - 19 * (eval read l3 (v / 19) - read 18))
  rw [← sound3 v, ← sound3 (v / 19), prefix4]

theorem step4 {a b total : ℕ} (lhs : q3 1865955979 = a) (rhs : q3 (1865955979 / 19) = b)
    (value : a - 19 * (b - 58) = total) : q4 1865955979 = total := by
  simpa only [q4, if_neg (by decide : ¬ 1865955979 < 361), lhs, rhs] using value

private theorem prefix5 : read 22 = 77 := by fourth_kernel_rfl

theorem sound5 (v : ℕ) : q5 v = eval read l5 v := by
  change (if v < 529 then read v else q4 v - 23 * (q4 (v / 23) - 77)) =
    (if v < 529 then read v else eval read l4 v - 23 * (eval read l4 (v / 23) - read 22))
  rw [← sound4 v, ← sound4 (v / 23), prefix5]

theorem step5 {a b total : ℕ} (lhs : q4 1865955979 = a) (rhs : q4 (1865955979 / 23) = b)
    (value : a - 23 * (b - 77) = total) : q5 1865955979 = total := by
  simpa only [q5, if_neg (by decide : ¬ 1865955979 < 529), lhs, rhs] using value

private theorem prefix6 : read 28 = 100 := by fourth_kernel_rfl

theorem sound6 (v : ℕ) : q6 v = eval read l6 v := by
  change (if v < 841 then read v else q5 v - 29 * (q5 (v / 29) - 100)) =
    (if v < 841 then read v else eval read l5 v - 29 * (eval read l5 (v / 29) - read 28))
  rw [← sound5 v, ← sound5 (v / 29), prefix6]

theorem step6 {a b total : ℕ} (lhs : q5 1865955979 = a) (rhs : q5 (1865955979 / 29) = b)
    (value : a - 29 * (b - 100) = total) : q6 1865955979 = total := by
  simpa only [q6, if_neg (by decide : ¬ 1865955979 < 841), lhs, rhs] using value

private theorem prefix7 : read 30 = 129 := by fourth_kernel_rfl

theorem sound7 (v : ℕ) : q7 v = eval read l7 v := by
  change (if v < 961 then read v else q6 v - 31 * (q6 (v / 31) - 129)) =
    (if v < 961 then read v else eval read l6 v - 31 * (eval read l6 (v / 31) - read 30))
  rw [← sound6 v, ← sound6 (v / 31), prefix7]

theorem step7 {a b total : ℕ} (lhs : q6 1865955979 = a) (rhs : q6 (1865955979 / 31) = b)
    (value : a - 31 * (b - 129) = total) : q7 1865955979 = total := by
  simpa only [q7, if_neg (by decide : ¬ 1865955979 < 961), lhs, rhs] using value

private theorem prefix8 : read 36 = 160 := by fourth_kernel_rfl

theorem sound8 (v : ℕ) : q8 v = eval read l8 v := by
  change (if v < 1369 then read v else q7 v - 37 * (q7 (v / 37) - 160)) =
    (if v < 1369 then read v else eval read l7 v - 37 * (eval read l7 (v / 37) - read 36))
  rw [← sound7 v, ← sound7 (v / 37), prefix8]

theorem step8 {a b total : ℕ} (lhs : q7 1865955979 = a) (rhs : q7 (1865955979 / 37) = b)
    (value : a - 37 * (b - 160) = total) : q8 1865955979 = total := by
  simpa only [q8, if_neg (by decide : ¬ 1865955979 < 1369), lhs, rhs] using value

private theorem prefix9 : read 40 = 197 := by fourth_kernel_rfl

theorem sound9 (v : ℕ) : q9 v = eval read l9 v := by
  change (if v < 1681 then read v else q8 v - 41 * (q8 (v / 41) - 197)) =
    (if v < 1681 then read v else eval read l8 v - 41 * (eval read l8 (v / 41) - read 40))
  rw [← sound8 v, ← sound8 (v / 41), prefix9]

theorem step9 {a b total : ℕ} (lhs : q8 1865955979 = a) (rhs : q8 (1865955979 / 41) = b)
    (value : a - 41 * (b - 197) = total) : q9 1865955979 = total := by
  simpa only [q9, if_neg (by decide : ¬ 1865955979 < 1681), lhs, rhs] using value

private theorem prefix10 : read 42 = 238 := by fourth_kernel_rfl

theorem sound10 (v : ℕ) : q10 v = eval read l10 v := by
  change (if v < 1849 then read v else q9 v - 43 * (q9 (v / 43) - 238)) =
    (if v < 1849 then read v else eval read l9 v - 43 * (eval read l9 (v / 43) - read 42))
  rw [← sound9 v, ← sound9 (v / 43), prefix10]

theorem step10 {a b total : ℕ} (lhs : q9 1865955979 = a) (rhs : q9 (1865955979 / 43) = b)
    (value : a - 43 * (b - 238) = total) : q10 1865955979 = total := by
  simpa only [q10, if_neg (by decide : ¬ 1865955979 < 1849), lhs, rhs] using value

private theorem prefix11 : read 46 = 281 := by fourth_kernel_rfl

theorem sound11 (v : ℕ) : q11 v = eval read l11 v := by
  change (if v < 2209 then read v else q10 v - 47 * (q10 (v / 47) - 281)) =
    (if v < 2209 then read v else eval read l10 v - 47 * (eval read l10 (v / 47) - read 46))
  rw [← sound10 v, ← sound10 (v / 47), prefix11]

theorem step11 {a b total : ℕ} (lhs : q10 1865955979 = a) (rhs : q10 (1865955979 / 47) = b)
    (value : a - 47 * (b - 281) = total) : q11 1865955979 = total := by
  simpa only [q11, if_neg (by decide : ¬ 1865955979 < 2209), lhs, rhs] using value

private theorem prefix12 : read 52 = 328 := by fourth_kernel_rfl

theorem sound12 (v : ℕ) : q12 v = eval read l12 v := by
  change (if v < 2809 then read v else q11 v - 53 * (q11 (v / 53) - 328)) =
    (if v < 2809 then read v else eval read l11 v - 53 * (eval read l11 (v / 53) - read 52))
  rw [← sound11 v, ← sound11 (v / 53), prefix12]

theorem step12 {a b total : ℕ} (lhs : q11 1865955979 = a) (rhs : q11 (1865955979 / 53) = b)
    (value : a - 53 * (b - 328) = total) : q12 1865955979 = total := by
  simpa only [q12, if_neg (by decide : ¬ 1865955979 < 2809), lhs, rhs] using value

private theorem prefix13 : read 58 = 381 := by fourth_kernel_rfl

theorem sound13 (v : ℕ) : q13 v = eval read l13 v := by
  change (if v < 3481 then read v else q12 v - 59 * (q12 (v / 59) - 381)) =
    (if v < 3481 then read v else eval read l12 v - 59 * (eval read l12 (v / 59) - read 58))
  rw [← sound12 v, ← sound12 (v / 59), prefix13]

theorem step13 {a b total : ℕ} (lhs : q12 1865955979 = a) (rhs : q12 (1865955979 / 59) = b)
    (value : a - 59 * (b - 381) = total) : q13 1865955979 = total := by
  simpa only [q13, if_neg (by decide : ¬ 1865955979 < 3481), lhs, rhs] using value

private theorem prefix14 : read 60 = 440 := by fourth_kernel_rfl

theorem sound14 (v : ℕ) : q14 v = eval read l14 v := by
  change (if v < 3721 then read v else q13 v - 61 * (q13 (v / 61) - 440)) =
    (if v < 3721 then read v else eval read l13 v - 61 * (eval read l13 (v / 61) - read 60))
  rw [← sound13 v, ← sound13 (v / 61), prefix14]

theorem step14 {a b total : ℕ} (lhs : q13 1865955979 = a) (rhs : q13 (1865955979 / 61) = b)
    (value : a - 61 * (b - 440) = total) : q14 1865955979 = total := by
  simpa only [q14, if_neg (by decide : ¬ 1865955979 < 3721), lhs, rhs] using value

private theorem prefix15 : read 66 = 501 := by fourth_kernel_rfl

theorem sound15 (v : ℕ) : q15 v = eval read l15 v := by
  change (if v < 4489 then read v else q14 v - 67 * (q14 (v / 67) - 501)) =
    (if v < 4489 then read v else eval read l14 v - 67 * (eval read l14 (v / 67) - read 66))
  rw [← sound14 v, ← sound14 (v / 67), prefix15]

theorem step15 {a b total : ℕ} (lhs : q14 1865955979 = a) (rhs : q14 (1865955979 / 67) = b)
    (value : a - 67 * (b - 501) = total) : q15 1865955979 = total := by
  simpa only [q15, if_neg (by decide : ¬ 1865955979 < 4489), lhs, rhs] using value

private theorem prefix16 : read 70 = 568 := by fourth_kernel_rfl

theorem sound16 (v : ℕ) : q16 v = eval read l16 v := by
  change (if v < 5041 then read v else q15 v - 71 * (q15 (v / 71) - 568)) =
    (if v < 5041 then read v else eval read l15 v - 71 * (eval read l15 (v / 71) - read 70))
  rw [← sound15 v, ← sound15 (v / 71), prefix16]

theorem step16 {a b total : ℕ} (lhs : q15 1865955979 = a) (rhs : q15 (1865955979 / 71) = b)
    (value : a - 71 * (b - 568) = total) : q16 1865955979 = total := by
  simpa only [q16, if_neg (by decide : ¬ 1865955979 < 5041), lhs, rhs] using value

private theorem prefix17 : read 72 = 639 := by fourth_kernel_rfl

theorem sound17 (v : ℕ) : q17 v = eval read l17 v := by
  change (if v < 5329 then read v else q16 v - 73 * (q16 (v / 73) - 639)) =
    (if v < 5329 then read v else eval read l16 v - 73 * (eval read l16 (v / 73) - read 72))
  rw [← sound16 v, ← sound16 (v / 73), prefix17]

theorem step17 {a b total : ℕ} (lhs : q16 1865955979 = a) (rhs : q16 (1865955979 / 73) = b)
    (value : a - 73 * (b - 639) = total) : q17 1865955979 = total := by
  simpa only [q17, if_neg (by decide : ¬ 1865955979 < 5329), lhs, rhs] using value

private theorem prefix18 : read 78 = 712 := by fourth_kernel_rfl

theorem sound18 (v : ℕ) : q18 v = eval read l18 v := by
  change (if v < 6241 then read v else q17 v - 79 * (q17 (v / 79) - 712)) =
    (if v < 6241 then read v else eval read l17 v - 79 * (eval read l17 (v / 79) - read 78))
  rw [← sound17 v, ← sound17 (v / 79), prefix18]

theorem step18 {a b total : ℕ} (lhs : q17 1865955979 = a) (rhs : q17 (1865955979 / 79) = b)
    (value : a - 79 * (b - 712) = total) : q18 1865955979 = total := by
  simpa only [q18, if_neg (by decide : ¬ 1865955979 < 6241), lhs, rhs] using value

private theorem prefix19 : read 82 = 791 := by fourth_kernel_rfl

theorem sound19 (v : ℕ) : q19 v = eval read l19 v := by
  change (if v < 6889 then read v else q18 v - 83 * (q18 (v / 83) - 791)) =
    (if v < 6889 then read v else eval read l18 v - 83 * (eval read l18 (v / 83) - read 82))
  rw [← sound18 v, ← sound18 (v / 83), prefix19]

theorem step19 {a b total : ℕ} (lhs : q18 1865955979 = a) (rhs : q18 (1865955979 / 83) = b)
    (value : a - 83 * (b - 791) = total) : q19 1865955979 = total := by
  simpa only [q19, if_neg (by decide : ¬ 1865955979 < 6889), lhs, rhs] using value

private theorem prefix20 : read 88 = 874 := by fourth_kernel_rfl

theorem sound20 (v : ℕ) : q20 v = eval read l20 v := by
  change (if v < 7921 then read v else q19 v - 89 * (q19 (v / 89) - 874)) =
    (if v < 7921 then read v else eval read l19 v - 89 * (eval read l19 (v / 89) - read 88))
  rw [← sound19 v, ← sound19 (v / 89), prefix20]

theorem step20 {a b total : ℕ} (lhs : q19 1865955979 = a) (rhs : q19 (1865955979 / 89) = b)
    (value : a - 89 * (b - 874) = total) : q20 1865955979 = total := by
  simpa only [q20, if_neg (by decide : ¬ 1865955979 < 7921), lhs, rhs] using value

private theorem prefix21 : read 96 = 963 := by fourth_kernel_rfl

theorem sound21 (v : ℕ) : q21 v = eval read l21 v := by
  change (if v < 9409 then read v else q20 v - 97 * (q20 (v / 97) - 963)) =
    (if v < 9409 then read v else eval read l20 v - 97 * (eval read l20 (v / 97) - read 96))
  rw [← sound20 v, ← sound20 (v / 97), prefix21]

theorem step21 {a b total : ℕ} (lhs : q20 1865955979 = a) (rhs : q20 (1865955979 / 97) = b)
    (value : a - 97 * (b - 963) = total) : q21 1865955979 = total := by
  simpa only [q21, if_neg (by decide : ¬ 1865955979 < 9409), lhs, rhs] using value

private theorem prefix22 : read 100 = 1060 := by fourth_kernel_rfl

theorem sound22 (v : ℕ) : q22 v = eval read l22 v := by
  change (if v < 10201 then read v else q21 v - 101 * (q21 (v / 101) - 1060)) =
    (if v < 10201 then read v else eval read l21 v - 101 * (eval read l21 (v / 101) - read 100))
  rw [← sound21 v, ← sound21 (v / 101), prefix22]

theorem step22 {a b total : ℕ} (lhs : q21 1865955979 = a) (rhs : q21 (1865955979 / 101) = b)
    (value : a - 101 * (b - 1060) = total) : q22 1865955979 = total := by
  simpa only [q22, if_neg (by decide : ¬ 1865955979 < 10201), lhs, rhs] using value

private theorem prefix23 : read 102 = 1161 := by fourth_kernel_rfl

theorem sound23 (v : ℕ) : q23 v = eval read l23 v := by
  change (if v < 10609 then read v else q22 v - 103 * (q22 (v / 103) - 1161)) =
    (if v < 10609 then read v else eval read l22 v - 103 * (eval read l22 (v / 103) - read 102))
  rw [← sound22 v, ← sound22 (v / 103), prefix23]

theorem step23 {a b total : ℕ} (lhs : q22 1865955979 = a) (rhs : q22 (1865955979 / 103) = b)
    (value : a - 103 * (b - 1161) = total) : q23 1865955979 = total := by
  simpa only [q23, if_neg (by decide : ¬ 1865955979 < 10609), lhs, rhs] using value

private theorem prefix24 : read 106 = 1264 := by fourth_kernel_rfl

theorem sound24 (v : ℕ) : q24 v = eval read l24 v := by
  change (if v < 11449 then read v else q23 v - 107 * (q23 (v / 107) - 1264)) =
    (if v < 11449 then read v else eval read l23 v - 107 * (eval read l23 (v / 107) - read 106))
  rw [← sound23 v, ← sound23 (v / 107), prefix24]

theorem step24 {a b total : ℕ} (lhs : q23 1865955979 = a) (rhs : q23 (1865955979 / 107) = b)
    (value : a - 107 * (b - 1264) = total) : q24 1865955979 = total := by
  simpa only [q24, if_neg (by decide : ¬ 1865955979 < 11449), lhs, rhs] using value

private theorem prefix25 : read 108 = 1371 := by fourth_kernel_rfl

theorem sound25 (v : ℕ) : q25 v = eval read l25 v := by
  change (if v < 11881 then read v else q24 v - 109 * (q24 (v / 109) - 1371)) =
    (if v < 11881 then read v else eval read l24 v - 109 * (eval read l24 (v / 109) - read 108))
  rw [← sound24 v, ← sound24 (v / 109), prefix25]

theorem step25 {a b total : ℕ} (lhs : q24 1865955979 = a) (rhs : q24 (1865955979 / 109) = b)
    (value : a - 109 * (b - 1371) = total) : q25 1865955979 = total := by
  simpa only [q25, if_neg (by decide : ¬ 1865955979 < 11881), lhs, rhs] using value

private theorem prefix26 : read 112 = 1480 := by fourth_kernel_rfl

theorem sound26 (v : ℕ) : q26 v = eval read l26 v := by
  change (if v < 12769 then read v else q25 v - 113 * (q25 (v / 113) - 1480)) =
    (if v < 12769 then read v else eval read l25 v - 113 * (eval read l25 (v / 113) - read 112))
  rw [← sound25 v, ← sound25 (v / 113), prefix26]

theorem step26 {a b total : ℕ} (lhs : q25 1865955979 = a) (rhs : q25 (1865955979 / 113) = b)
    (value : a - 113 * (b - 1480) = total) : q26 1865955979 = total := by
  simpa only [q26, if_neg (by decide : ¬ 1865955979 < 12769), lhs, rhs] using value

private theorem prefix27 : read 126 = 1593 := by fourth_kernel_rfl

theorem sound27 (v : ℕ) : q27 v = eval read l27 v := by
  change (if v < 16129 then read v else q26 v - 127 * (q26 (v / 127) - 1593)) =
    (if v < 16129 then read v else eval read l26 v - 127 * (eval read l26 (v / 127) - read 126))
  rw [← sound26 v, ← sound26 (v / 127), prefix27]

theorem step27 {a b total : ℕ} (lhs : q26 1865955979 = a) (rhs : q26 (1865955979 / 127) = b)
    (value : a - 127 * (b - 1593) = total) : q27 1865955979 = total := by
  simpa only [q27, if_neg (by decide : ¬ 1865955979 < 16129), lhs, rhs] using value

private theorem prefix28 : read 130 = 1720 := by fourth_kernel_rfl

theorem sound28 (v : ℕ) : q28 v = eval read l28 v := by
  change (if v < 17161 then read v else q27 v - 131 * (q27 (v / 131) - 1720)) =
    (if v < 17161 then read v else eval read l27 v - 131 * (eval read l27 (v / 131) - read 130))
  rw [← sound27 v, ← sound27 (v / 131), prefix28]

theorem step28 {a b total : ℕ} (lhs : q27 1865955979 = a) (rhs : q27 (1865955979 / 131) = b)
    (value : a - 131 * (b - 1720) = total) : q28 1865955979 = total := by
  simpa only [q28, if_neg (by decide : ¬ 1865955979 < 17161), lhs, rhs] using value

private theorem prefix29 : read 136 = 1851 := by fourth_kernel_rfl

theorem sound29 (v : ℕ) : q29 v = eval read l29 v := by
  change (if v < 18769 then read v else q28 v - 137 * (q28 (v / 137) - 1851)) =
    (if v < 18769 then read v else eval read l28 v - 137 * (eval read l28 (v / 137) - read 136))
  rw [← sound28 v, ← sound28 (v / 137), prefix29]

theorem step29 {a b total : ℕ} (lhs : q28 1865955979 = a) (rhs : q28 (1865955979 / 137) = b)
    (value : a - 137 * (b - 1851) = total) : q29 1865955979 = total := by
  simpa only [q29, if_neg (by decide : ¬ 1865955979 < 18769), lhs, rhs] using value

private theorem prefix30 : read 138 = 1988 := by fourth_kernel_rfl

theorem sound30 (v : ℕ) : q30 v = eval read l30 v := by
  change (if v < 19321 then read v else q29 v - 139 * (q29 (v / 139) - 1988)) =
    (if v < 19321 then read v else eval read l29 v - 139 * (eval read l29 (v / 139) - read 138))
  rw [← sound29 v, ← sound29 (v / 139), prefix30]

theorem step30 {a b total : ℕ} (lhs : q29 1865955979 = a) (rhs : q29 (1865955979 / 139) = b)
    (value : a - 139 * (b - 1988) = total) : q30 1865955979 = total := by
  simpa only [q30, if_neg (by decide : ¬ 1865955979 < 19321), lhs, rhs] using value

private theorem prefix31 : read 148 = 2127 := by fourth_kernel_rfl

theorem sound31 (v : ℕ) : q31 v = eval read l31 v := by
  change (if v < 22201 then read v else q30 v - 149 * (q30 (v / 149) - 2127)) =
    (if v < 22201 then read v else eval read l30 v - 149 * (eval read l30 (v / 149) - read 148))
  rw [← sound30 v, ← sound30 (v / 149), prefix31]

theorem step31 {a b total : ℕ} (lhs : q30 1865955979 = a) (rhs : q30 (1865955979 / 149) = b)
    (value : a - 149 * (b - 2127) = total) : q31 1865955979 = total := by
  simpa only [q31, if_neg (by decide : ¬ 1865955979 < 22201), lhs, rhs] using value

private theorem prefix32 : read 150 = 2276 := by fourth_kernel_rfl

theorem sound32 (v : ℕ) : q32 v = eval read l32 v := by
  change (if v < 22801 then read v else q31 v - 151 * (q31 (v / 151) - 2276)) =
    (if v < 22801 then read v else eval read l31 v - 151 * (eval read l31 (v / 151) - read 150))
  rw [← sound31 v, ← sound31 (v / 151), prefix32]

theorem step32 {a b total : ℕ} (lhs : q31 1865955979 = a) (rhs : q31 (1865955979 / 151) = b)
    (value : a - 151 * (b - 2276) = total) : q32 1865955979 = total := by
  simpa only [q32, if_neg (by decide : ¬ 1865955979 < 22801), lhs, rhs] using value

private theorem prefix33 : read 156 = 2427 := by fourth_kernel_rfl

theorem sound33 (v : ℕ) : q33 v = eval read l33 v := by
  change (if v < 24649 then read v else q32 v - 157 * (q32 (v / 157) - 2427)) =
    (if v < 24649 then read v else eval read l32 v - 157 * (eval read l32 (v / 157) - read 156))
  rw [← sound32 v, ← sound32 (v / 157), prefix33]

theorem step33 {a b total : ℕ} (lhs : q32 1865955979 = a) (rhs : q32 (1865955979 / 157) = b)
    (value : a - 157 * (b - 2427) = total) : q33 1865955979 = total := by
  simpa only [q33, if_neg (by decide : ¬ 1865955979 < 24649), lhs, rhs] using value

private theorem prefix34 : read 162 = 2584 := by fourth_kernel_rfl

theorem sound34 (v : ℕ) : q34 v = eval read l34 v := by
  change (if v < 26569 then read v else q33 v - 163 * (q33 (v / 163) - 2584)) =
    (if v < 26569 then read v else eval read l33 v - 163 * (eval read l33 (v / 163) - read 162))
  rw [← sound33 v, ← sound33 (v / 163), prefix34]

theorem step34 {a b total : ℕ} (lhs : q33 1865955979 = a) (rhs : q33 (1865955979 / 163) = b)
    (value : a - 163 * (b - 2584) = total) : q34 1865955979 = total := by
  simpa only [q34, if_neg (by decide : ¬ 1865955979 < 26569), lhs, rhs] using value

private theorem prefix35 : read 166 = 2747 := by fourth_kernel_rfl

theorem sound35 (v : ℕ) : q35 v = eval read l35 v := by
  change (if v < 27889 then read v else q34 v - 167 * (q34 (v / 167) - 2747)) =
    (if v < 27889 then read v else eval read l34 v - 167 * (eval read l34 (v / 167) - read 166))
  rw [← sound34 v, ← sound34 (v / 167), prefix35]

theorem step35 {a b total : ℕ} (lhs : q34 1865955979 = a) (rhs : q34 (1865955979 / 167) = b)
    (value : a - 167 * (b - 2747) = total) : q35 1865955979 = total := by
  simpa only [q35, if_neg (by decide : ¬ 1865955979 < 27889), lhs, rhs] using value

private theorem prefix36 : read 172 = 2914 := by fourth_kernel_rfl

theorem sound36 (v : ℕ) : q36 v = eval read l36 v := by
  change (if v < 29929 then read v else q35 v - 173 * (q35 (v / 173) - 2914)) =
    (if v < 29929 then read v else eval read l35 v - 173 * (eval read l35 (v / 173) - read 172))
  rw [← sound35 v, ← sound35 (v / 173), prefix36]

theorem step36 {a b total : ℕ} (lhs : q35 1865955979 = a) (rhs : q35 (1865955979 / 173) = b)
    (value : a - 173 * (b - 2914) = total) : q36 1865955979 = total := by
  simpa only [q36, if_neg (by decide : ¬ 1865955979 < 29929), lhs, rhs] using value

private theorem prefix37 : read 178 = 3087 := by fourth_kernel_rfl

theorem sound37 (v : ℕ) : q37 v = eval read l37 v := by
  change (if v < 32041 then read v else q36 v - 179 * (q36 (v / 179) - 3087)) =
    (if v < 32041 then read v else eval read l36 v - 179 * (eval read l36 (v / 179) - read 178))
  rw [← sound36 v, ← sound36 (v / 179), prefix37]

theorem step37 {a b total : ℕ} (lhs : q36 1865955979 = a) (rhs : q36 (1865955979 / 179) = b)
    (value : a - 179 * (b - 3087) = total) : q37 1865955979 = total := by
  simpa only [q37, if_neg (by decide : ¬ 1865955979 < 32041), lhs, rhs] using value

private theorem prefix38 : read 180 = 3266 := by fourth_kernel_rfl

theorem sound38 (v : ℕ) : q38 v = eval read l38 v := by
  change (if v < 32761 then read v else q37 v - 181 * (q37 (v / 181) - 3266)) =
    (if v < 32761 then read v else eval read l37 v - 181 * (eval read l37 (v / 181) - read 180))
  rw [← sound37 v, ← sound37 (v / 181), prefix38]

theorem step38 {a b total : ℕ} (lhs : q37 1865955979 = a) (rhs : q37 (1865955979 / 181) = b)
    (value : a - 181 * (b - 3266) = total) : q38 1865955979 = total := by
  simpa only [q38, if_neg (by decide : ¬ 1865955979 < 32761), lhs, rhs] using value

private theorem prefix39 : read 190 = 3447 := by fourth_kernel_rfl

theorem sound39 (v : ℕ) : q39 v = eval read l39 v := by
  change (if v < 36481 then read v else q38 v - 191 * (q38 (v / 191) - 3447)) =
    (if v < 36481 then read v else eval read l38 v - 191 * (eval read l38 (v / 191) - read 190))
  rw [← sound38 v, ← sound38 (v / 191), prefix39]

theorem step39 {a b total : ℕ} (lhs : q38 1865955979 = a) (rhs : q38 (1865955979 / 191) = b)
    (value : a - 191 * (b - 3447) = total) : q39 1865955979 = total := by
  simpa only [q39, if_neg (by decide : ¬ 1865955979 < 36481), lhs, rhs] using value

private theorem prefix40 : read 192 = 3638 := by fourth_kernel_rfl

theorem sound40 (v : ℕ) : q40 v = eval read l40 v := by
  change (if v < 37249 then read v else q39 v - 193 * (q39 (v / 193) - 3638)) =
    (if v < 37249 then read v else eval read l39 v - 193 * (eval read l39 (v / 193) - read 192))
  rw [← sound39 v, ← sound39 (v / 193), prefix40]

theorem step40 {a b total : ℕ} (lhs : q39 1865955979 = a) (rhs : q39 (1865955979 / 193) = b)
    (value : a - 193 * (b - 3638) = total) : q40 1865955979 = total := by
  simpa only [q40, if_neg (by decide : ¬ 1865955979 < 37249), lhs, rhs] using value

private theorem prefix41 : read 196 = 3831 := by fourth_kernel_rfl

theorem sound41 (v : ℕ) : q41 v = eval read l41 v := by
  change (if v < 38809 then read v else q40 v - 197 * (q40 (v / 197) - 3831)) =
    (if v < 38809 then read v else eval read l40 v - 197 * (eval read l40 (v / 197) - read 196))
  rw [← sound40 v, ← sound40 (v / 197), prefix41]

theorem step41 {a b total : ℕ} (lhs : q40 1865955979 = a) (rhs : q40 (1865955979 / 197) = b)
    (value : a - 197 * (b - 3831) = total) : q41 1865955979 = total := by
  simpa only [q41, if_neg (by decide : ¬ 1865955979 < 38809), lhs, rhs] using value

private theorem prefix42 : read 198 = 4028 := by fourth_kernel_rfl

theorem sound42 (v : ℕ) : q42 v = eval read l42 v := by
  change (if v < 39601 then read v else q41 v - 199 * (q41 (v / 199) - 4028)) =
    (if v < 39601 then read v else eval read l41 v - 199 * (eval read l41 (v / 199) - read 198))
  rw [← sound41 v, ← sound41 (v / 199), prefix42]

theorem step42 {a b total : ℕ} (lhs : q41 1865955979 = a) (rhs : q41 (1865955979 / 199) = b)
    (value : a - 199 * (b - 4028) = total) : q42 1865955979 = total := by
  simpa only [q42, if_neg (by decide : ¬ 1865955979 < 39601), lhs, rhs] using value

private theorem prefix43 : read 210 = 4227 := by fourth_kernel_rfl

theorem sound43 (v : ℕ) : q43 v = eval read l43 v := by
  change (if v < 44521 then read v else q42 v - 211 * (q42 (v / 211) - 4227)) =
    (if v < 44521 then read v else eval read l42 v - 211 * (eval read l42 (v / 211) - read 210))
  rw [← sound42 v, ← sound42 (v / 211), prefix43]

theorem step43 {a b total : ℕ} (lhs : q42 1865955979 = a) (rhs : q42 (1865955979 / 211) = b)
    (value : a - 211 * (b - 4227) = total) : q43 1865955979 = total := by
  simpa only [q43, if_neg (by decide : ¬ 1865955979 < 44521), lhs, rhs] using value

private theorem prefix44 : read 222 = 4438 := by fourth_kernel_rfl

theorem sound44 (v : ℕ) : q44 v = eval read l44 v := by
  change (if v < 49729 then read v else q43 v - 223 * (q43 (v / 223) - 4438)) =
    (if v < 49729 then read v else eval read l43 v - 223 * (eval read l43 (v / 223) - read 222))
  rw [← sound43 v, ← sound43 (v / 223), prefix44]

theorem step44 {a b total : ℕ} (lhs : q43 1865955979 = a) (rhs : q43 (1865955979 / 223) = b)
    (value : a - 223 * (b - 4438) = total) : q44 1865955979 = total := by
  simpa only [q44, if_neg (by decide : ¬ 1865955979 < 49729), lhs, rhs] using value

private theorem prefix45 : read 226 = 4661 := by fourth_kernel_rfl

theorem sound45 (v : ℕ) : q45 v = eval read l45 v := by
  change (if v < 51529 then read v else q44 v - 227 * (q44 (v / 227) - 4661)) =
    (if v < 51529 then read v else eval read l44 v - 227 * (eval read l44 (v / 227) - read 226))
  rw [← sound44 v, ← sound44 (v / 227), prefix45]

theorem step45 {a b total : ℕ} (lhs : q44 1865955979 = a) (rhs : q44 (1865955979 / 227) = b)
    (value : a - 227 * (b - 4661) = total) : q45 1865955979 = total := by
  simpa only [q45, if_neg (by decide : ¬ 1865955979 < 51529), lhs, rhs] using value

private theorem prefix46 : read 228 = 4888 := by fourth_kernel_rfl

theorem sound46 (v : ℕ) : q46 v = eval read l46 v := by
  change (if v < 52441 then read v else q45 v - 229 * (q45 (v / 229) - 4888)) =
    (if v < 52441 then read v else eval read l45 v - 229 * (eval read l45 (v / 229) - read 228))
  rw [← sound45 v, ← sound45 (v / 229), prefix46]

theorem step46 {a b total : ℕ} (lhs : q45 1865955979 = a) (rhs : q45 (1865955979 / 229) = b)
    (value : a - 229 * (b - 4888) = total) : q46 1865955979 = total := by
  simpa only [q46, if_neg (by decide : ¬ 1865955979 < 52441), lhs, rhs] using value

private theorem prefix47 : read 232 = 5117 := by fourth_kernel_rfl

theorem sound47 (v : ℕ) : q47 v = eval read l47 v := by
  change (if v < 54289 then read v else q46 v - 233 * (q46 (v / 233) - 5117)) =
    (if v < 54289 then read v else eval read l46 v - 233 * (eval read l46 (v / 233) - read 232))
  rw [← sound46 v, ← sound46 (v / 233), prefix47]

theorem step47 {a b total : ℕ} (lhs : q46 1865955979 = a) (rhs : q46 (1865955979 / 233) = b)
    (value : a - 233 * (b - 5117) = total) : q47 1865955979 = total := by
  simpa only [q47, if_neg (by decide : ¬ 1865955979 < 54289), lhs, rhs] using value

private theorem prefix48 : read 238 = 5350 := by fourth_kernel_rfl

theorem sound48 (v : ℕ) : q48 v = eval read l48 v := by
  change (if v < 57121 then read v else q47 v - 239 * (q47 (v / 239) - 5350)) =
    (if v < 57121 then read v else eval read l47 v - 239 * (eval read l47 (v / 239) - read 238))
  rw [← sound47 v, ← sound47 (v / 239), prefix48]

theorem step48 {a b total : ℕ} (lhs : q47 1865955979 = a) (rhs : q47 (1865955979 / 239) = b)
    (value : a - 239 * (b - 5350) = total) : q48 1865955979 = total := by
  simpa only [q48, if_neg (by decide : ¬ 1865955979 < 57121), lhs, rhs] using value

private theorem prefix49 : read 240 = 5589 := by fourth_kernel_rfl

theorem sound49 (v : ℕ) : q49 v = eval read l49 v := by
  change (if v < 58081 then read v else q48 v - 241 * (q48 (v / 241) - 5589)) =
    (if v < 58081 then read v else eval read l48 v - 241 * (eval read l48 (v / 241) - read 240))
  rw [← sound48 v, ← sound48 (v / 241), prefix49]

theorem step49 {a b total : ℕ} (lhs : q48 1865955979 = a) (rhs : q48 (1865955979 / 241) = b)
    (value : a - 241 * (b - 5589) = total) : q49 1865955979 = total := by
  simpa only [q49, if_neg (by decide : ¬ 1865955979 < 58081), lhs, rhs] using value

private theorem prefix50 : read 250 = 5830 := by fourth_kernel_rfl

theorem sound50 (v : ℕ) : q50 v = eval read l50 v := by
  change (if v < 63001 then read v else q49 v - 251 * (q49 (v / 251) - 5830)) =
    (if v < 63001 then read v else eval read l49 v - 251 * (eval read l49 (v / 251) - read 250))
  rw [← sound49 v, ← sound49 (v / 251), prefix50]

theorem step50 {a b total : ℕ} (lhs : q49 1865955979 = a) (rhs : q49 (1865955979 / 251) = b)
    (value : a - 251 * (b - 5830) = total) : q50 1865955979 = total := by
  simpa only [q50, if_neg (by decide : ¬ 1865955979 < 63001), lhs, rhs] using value

private theorem prefix51 : read 256 = 6081 := by fourth_kernel_rfl

theorem sound51 (v : ℕ) : q51 v = eval read l51 v := by
  change (if v < 66049 then read v else q50 v - 257 * (q50 (v / 257) - 6081)) =
    (if v < 66049 then read v else eval read l50 v - 257 * (eval read l50 (v / 257) - read 256))
  rw [← sound50 v, ← sound50 (v / 257), prefix51]

theorem step51 {a b total : ℕ} (lhs : q50 1865955979 = a) (rhs : q50 (1865955979 / 257) = b)
    (value : a - 257 * (b - 6081) = total) : q51 1865955979 = total := by
  simpa only [q51, if_neg (by decide : ¬ 1865955979 < 66049), lhs, rhs] using value

private theorem prefix52 : read 262 = 6338 := by fourth_kernel_rfl

theorem sound52 (v : ℕ) : q52 v = eval read l52 v := by
  change (if v < 69169 then read v else q51 v - 263 * (q51 (v / 263) - 6338)) =
    (if v < 69169 then read v else eval read l51 v - 263 * (eval read l51 (v / 263) - read 262))
  rw [← sound51 v, ← sound51 (v / 263), prefix52]

theorem step52 {a b total : ℕ} (lhs : q51 1865955979 = a) (rhs : q51 (1865955979 / 263) = b)
    (value : a - 263 * (b - 6338) = total) : q52 1865955979 = total := by
  simpa only [q52, if_neg (by decide : ¬ 1865955979 < 69169), lhs, rhs] using value

private theorem prefix53 : read 268 = 6601 := by fourth_kernel_rfl

theorem sound53 (v : ℕ) : q53 v = eval read l53 v := by
  change (if v < 72361 then read v else q52 v - 269 * (q52 (v / 269) - 6601)) =
    (if v < 72361 then read v else eval read l52 v - 269 * (eval read l52 (v / 269) - read 268))
  rw [← sound52 v, ← sound52 (v / 269), prefix53]

theorem step53 {a b total : ℕ} (lhs : q52 1865955979 = a) (rhs : q52 (1865955979 / 269) = b)
    (value : a - 269 * (b - 6601) = total) : q53 1865955979 = total := by
  simpa only [q53, if_neg (by decide : ¬ 1865955979 < 72361), lhs, rhs] using value

private theorem prefix54 : read 270 = 6870 := by fourth_kernel_rfl

theorem sound54 (v : ℕ) : q54 v = eval read l54 v := by
  change (if v < 73441 then read v else q53 v - 271 * (q53 (v / 271) - 6870)) =
    (if v < 73441 then read v else eval read l53 v - 271 * (eval read l53 (v / 271) - read 270))
  rw [← sound53 v, ← sound53 (v / 271), prefix54]

theorem step54 {a b total : ℕ} (lhs : q53 1865955979 = a) (rhs : q53 (1865955979 / 271) = b)
    (value : a - 271 * (b - 6870) = total) : q54 1865955979 = total := by
  simpa only [q54, if_neg (by decide : ¬ 1865955979 < 73441), lhs, rhs] using value

private theorem prefix55 : read 276 = 7141 := by fourth_kernel_rfl

theorem sound55 (v : ℕ) : q55 v = eval read l55 v := by
  change (if v < 76729 then read v else q54 v - 277 * (q54 (v / 277) - 7141)) =
    (if v < 76729 then read v else eval read l54 v - 277 * (eval read l54 (v / 277) - read 276))
  rw [← sound54 v, ← sound54 (v / 277), prefix55]

theorem step55 {a b total : ℕ} (lhs : q54 1865955979 = a) (rhs : q54 (1865955979 / 277) = b)
    (value : a - 277 * (b - 7141) = total) : q55 1865955979 = total := by
  simpa only [q55, if_neg (by decide : ¬ 1865955979 < 76729), lhs, rhs] using value

private theorem prefix56 : read 280 = 7418 := by fourth_kernel_rfl

theorem sound56 (v : ℕ) : q56 v = eval read l56 v := by
  change (if v < 78961 then read v else q55 v - 281 * (q55 (v / 281) - 7418)) =
    (if v < 78961 then read v else eval read l55 v - 281 * (eval read l55 (v / 281) - read 280))
  rw [← sound55 v, ← sound55 (v / 281), prefix56]

theorem step56 {a b total : ℕ} (lhs : q55 1865955979 = a) (rhs : q55 (1865955979 / 281) = b)
    (value : a - 281 * (b - 7418) = total) : q56 1865955979 = total := by
  simpa only [q56, if_neg (by decide : ¬ 1865955979 < 78961), lhs, rhs] using value

private theorem prefix57 : read 282 = 7699 := by fourth_kernel_rfl

theorem sound57 (v : ℕ) : q57 v = eval read l57 v := by
  change (if v < 80089 then read v else q56 v - 283 * (q56 (v / 283) - 7699)) =
    (if v < 80089 then read v else eval read l56 v - 283 * (eval read l56 (v / 283) - read 282))
  rw [← sound56 v, ← sound56 (v / 283), prefix57]

theorem step57 {a b total : ℕ} (lhs : q56 1865955979 = a) (rhs : q56 (1865955979 / 283) = b)
    (value : a - 283 * (b - 7699) = total) : q57 1865955979 = total := by
  simpa only [q57, if_neg (by decide : ¬ 1865955979 < 80089), lhs, rhs] using value

private theorem prefix58 : read 292 = 7982 := by fourth_kernel_rfl

theorem sound58 (v : ℕ) : q58 v = eval read l58 v := by
  change (if v < 85849 then read v else q57 v - 293 * (q57 (v / 293) - 7982)) =
    (if v < 85849 then read v else eval read l57 v - 293 * (eval read l57 (v / 293) - read 292))
  rw [← sound57 v, ← sound57 (v / 293), prefix58]

theorem step58 {a b total : ℕ} (lhs : q57 1865955979 = a) (rhs : q57 (1865955979 / 293) = b)
    (value : a - 293 * (b - 7982) = total) : q58 1865955979 = total := by
  simpa only [q58, if_neg (by decide : ¬ 1865955979 < 85849), lhs, rhs] using value

private theorem prefix59 : read 306 = 8275 := by fourth_kernel_rfl

theorem sound59 (v : ℕ) : q59 v = eval read l59 v := by
  change (if v < 94249 then read v else q58 v - 307 * (q58 (v / 307) - 8275)) =
    (if v < 94249 then read v else eval read l58 v - 307 * (eval read l58 (v / 307) - read 306))
  rw [← sound58 v, ← sound58 (v / 307), prefix59]

theorem step59 {a b total : ℕ} (lhs : q58 1865955979 = a) (rhs : q58 (1865955979 / 307) = b)
    (value : a - 307 * (b - 8275) = total) : q59 1865955979 = total := by
  simpa only [q59, if_neg (by decide : ¬ 1865955979 < 94249), lhs, rhs] using value

private theorem prefix60 : read 310 = 8582 := by fourth_kernel_rfl

theorem sound60 (v : ℕ) : q60 v = eval read l60 v := by
  change (if v < 96721 then read v else q59 v - 311 * (q59 (v / 311) - 8582)) =
    (if v < 96721 then read v else eval read l59 v - 311 * (eval read l59 (v / 311) - read 310))
  rw [← sound59 v, ← sound59 (v / 311), prefix60]

theorem step60 {a b total : ℕ} (lhs : q59 1865955979 = a) (rhs : q59 (1865955979 / 311) = b)
    (value : a - 311 * (b - 8582) = total) : q60 1865955979 = total := by
  simpa only [q60, if_neg (by decide : ¬ 1865955979 < 96721), lhs, rhs] using value

private theorem prefix61 : read 312 = 8893 := by fourth_kernel_rfl

theorem sound61 (v : ℕ) : q61 v = eval read l61 v := by
  change (if v < 97969 then read v else q60 v - 313 * (q60 (v / 313) - 8893)) =
    (if v < 97969 then read v else eval read l60 v - 313 * (eval read l60 (v / 313) - read 312))
  rw [← sound60 v, ← sound60 (v / 313), prefix61]

theorem step61 {a b total : ℕ} (lhs : q60 1865955979 = a) (rhs : q60 (1865955979 / 313) = b)
    (value : a - 313 * (b - 8893) = total) : q61 1865955979 = total := by
  simpa only [q61, if_neg (by decide : ¬ 1865955979 < 97969), lhs, rhs] using value

private theorem prefix62 : read 316 = 9206 := by fourth_kernel_rfl

theorem sound62 (v : ℕ) : q62 v = eval read l62 v := by
  change (if v < 100489 then read v else q61 v - 317 * (q61 (v / 317) - 9206)) =
    (if v < 100489 then read v else eval read l61 v - 317 * (eval read l61 (v / 317) - read 316))
  rw [← sound61 v, ← sound61 (v / 317), prefix62]

theorem step62 {a b total : ℕ} (lhs : q61 1865955979 = a) (rhs : q61 (1865955979 / 317) = b)
    (value : a - 317 * (b - 9206) = total) : q62 1865955979 = total := by
  simpa only [q62, if_neg (by decide : ¬ 1865955979 < 100489), lhs, rhs] using value

private theorem prefix63 : read 330 = 9523 := by fourth_kernel_rfl

theorem sound63 (v : ℕ) : q63 v = eval read l63 v := by
  change (if v < 109561 then read v else q62 v - 331 * (q62 (v / 331) - 9523)) =
    (if v < 109561 then read v else eval read l62 v - 331 * (eval read l62 (v / 331) - read 330))
  rw [← sound62 v, ← sound62 (v / 331), prefix63]

theorem step63 {a b total : ℕ} (lhs : q62 1865955979 = a) (rhs : q62 (1865955979 / 331) = b)
    (value : a - 331 * (b - 9523) = total) : q63 1865955979 = total := by
  simpa only [q63, if_neg (by decide : ¬ 1865955979 < 109561), lhs, rhs] using value

private theorem prefix64 : read 336 = 9854 := by fourth_kernel_rfl

theorem sound64 (v : ℕ) : q64 v = eval read l64 v := by
  change (if v < 113569 then read v else q63 v - 337 * (q63 (v / 337) - 9854)) =
    (if v < 113569 then read v else eval read l63 v - 337 * (eval read l63 (v / 337) - read 336))
  rw [← sound63 v, ← sound63 (v / 337), prefix64]

theorem step64 {a b total : ℕ} (lhs : q63 1865955979 = a) (rhs : q63 (1865955979 / 337) = b)
    (value : a - 337 * (b - 9854) = total) : q64 1865955979 = total := by
  simpa only [q64, if_neg (by decide : ¬ 1865955979 < 113569), lhs, rhs] using value

private theorem prefix65 : read 346 = 10191 := by fourth_kernel_rfl

theorem sound65 (v : ℕ) : q65 v = eval read l65 v := by
  change (if v < 120409 then read v else q64 v - 347 * (q64 (v / 347) - 10191)) =
    (if v < 120409 then read v else eval read l64 v - 347 * (eval read l64 (v / 347) - read 346))
  rw [← sound64 v, ← sound64 (v / 347), prefix65]

theorem step65 {a b total : ℕ} (lhs : q64 1865955979 = a) (rhs : q64 (1865955979 / 347) = b)
    (value : a - 347 * (b - 10191) = total) : q65 1865955979 = total := by
  simpa only [q65, if_neg (by decide : ¬ 1865955979 < 120409), lhs, rhs] using value

private theorem prefix66 : read 348 = 10538 := by fourth_kernel_rfl

theorem sound66 (v : ℕ) : q66 v = eval read l66 v := by
  change (if v < 121801 then read v else q65 v - 349 * (q65 (v / 349) - 10538)) =
    (if v < 121801 then read v else eval read l65 v - 349 * (eval read l65 (v / 349) - read 348))
  rw [← sound65 v, ← sound65 (v / 349), prefix66]

theorem step66 {a b total : ℕ} (lhs : q65 1865955979 = a) (rhs : q65 (1865955979 / 349) = b)
    (value : a - 349 * (b - 10538) = total) : q66 1865955979 = total := by
  simpa only [q66, if_neg (by decide : ¬ 1865955979 < 121801), lhs, rhs] using value

private theorem prefix67 : read 352 = 10887 := by fourth_kernel_rfl

theorem sound67 (v : ℕ) : q67 v = eval read l67 v := by
  change (if v < 124609 then read v else q66 v - 353 * (q66 (v / 353) - 10887)) =
    (if v < 124609 then read v else eval read l66 v - 353 * (eval read l66 (v / 353) - read 352))
  rw [← sound66 v, ← sound66 (v / 353), prefix67]

theorem step67 {a b total : ℕ} (lhs : q66 1865955979 = a) (rhs : q66 (1865955979 / 353) = b)
    (value : a - 353 * (b - 10887) = total) : q67 1865955979 = total := by
  simpa only [q67, if_neg (by decide : ¬ 1865955979 < 124609), lhs, rhs] using value

private theorem prefix68 : read 358 = 11240 := by fourth_kernel_rfl

theorem sound68 (v : ℕ) : q68 v = eval read l68 v := by
  change (if v < 128881 then read v else q67 v - 359 * (q67 (v / 359) - 11240)) =
    (if v < 128881 then read v else eval read l67 v - 359 * (eval read l67 (v / 359) - read 358))
  rw [← sound67 v, ← sound67 (v / 359), prefix68]

theorem step68 {a b total : ℕ} (lhs : q67 1865955979 = a) (rhs : q67 (1865955979 / 359) = b)
    (value : a - 359 * (b - 11240) = total) : q68 1865955979 = total := by
  simpa only [q68, if_neg (by decide : ¬ 1865955979 < 128881), lhs, rhs] using value

private theorem prefix69 : read 366 = 11599 := by fourth_kernel_rfl

theorem sound69 (v : ℕ) : q69 v = eval read l69 v := by
  change (if v < 134689 then read v else q68 v - 367 * (q68 (v / 367) - 11599)) =
    (if v < 134689 then read v else eval read l68 v - 367 * (eval read l68 (v / 367) - read 366))
  rw [← sound68 v, ← sound68 (v / 367), prefix69]

theorem step69 {a b total : ℕ} (lhs : q68 1865955979 = a) (rhs : q68 (1865955979 / 367) = b)
    (value : a - 367 * (b - 11599) = total) : q69 1865955979 = total := by
  simpa only [q69, if_neg (by decide : ¬ 1865955979 < 134689), lhs, rhs] using value

private theorem prefix70 : read 372 = 11966 := by fourth_kernel_rfl

theorem sound70 (v : ℕ) : q70 v = eval read l70 v := by
  change (if v < 139129 then read v else q69 v - 373 * (q69 (v / 373) - 11966)) =
    (if v < 139129 then read v else eval read l69 v - 373 * (eval read l69 (v / 373) - read 372))
  rw [← sound69 v, ← sound69 (v / 373), prefix70]

theorem step70 {a b total : ℕ} (lhs : q69 1865955979 = a) (rhs : q69 (1865955979 / 373) = b)
    (value : a - 373 * (b - 11966) = total) : q70 1865955979 = total := by
  simpa only [q70, if_neg (by decide : ¬ 1865955979 < 139129), lhs, rhs] using value

private theorem prefix71 : read 378 = 12339 := by fourth_kernel_rfl

theorem sound71 (v : ℕ) : q71 v = eval read l71 v := by
  change (if v < 143641 then read v else q70 v - 379 * (q70 (v / 379) - 12339)) =
    (if v < 143641 then read v else eval read l70 v - 379 * (eval read l70 (v / 379) - read 378))
  rw [← sound70 v, ← sound70 (v / 379), prefix71]

theorem step71 {a b total : ℕ} (lhs : q70 1865955979 = a) (rhs : q70 (1865955979 / 379) = b)
    (value : a - 379 * (b - 12339) = total) : q71 1865955979 = total := by
  simpa only [q71, if_neg (by decide : ¬ 1865955979 < 143641), lhs, rhs] using value

private theorem prefix72 : read 382 = 12718 := by fourth_kernel_rfl

theorem sound72 (v : ℕ) : q72 v = eval read l72 v := by
  change (if v < 146689 then read v else q71 v - 383 * (q71 (v / 383) - 12718)) =
    (if v < 146689 then read v else eval read l71 v - 383 * (eval read l71 (v / 383) - read 382))
  rw [← sound71 v, ← sound71 (v / 383), prefix72]

theorem step72 {a b total : ℕ} (lhs : q71 1865955979 = a) (rhs : q71 (1865955979 / 383) = b)
    (value : a - 383 * (b - 12718) = total) : q72 1865955979 = total := by
  simpa only [q72, if_neg (by decide : ¬ 1865955979 < 146689), lhs, rhs] using value

private theorem prefix73 : read 388 = 13101 := by fourth_kernel_rfl

theorem sound73 (v : ℕ) : q73 v = eval read l73 v := by
  change (if v < 151321 then read v else q72 v - 389 * (q72 (v / 389) - 13101)) =
    (if v < 151321 then read v else eval read l72 v - 389 * (eval read l72 (v / 389) - read 388))
  rw [← sound72 v, ← sound72 (v / 389), prefix73]

theorem step73 {a b total : ℕ} (lhs : q72 1865955979 = a) (rhs : q72 (1865955979 / 389) = b)
    (value : a - 389 * (b - 13101) = total) : q73 1865955979 = total := by
  simpa only [q73, if_neg (by decide : ¬ 1865955979 < 151321), lhs, rhs] using value

private theorem prefix74 : read 396 = 13490 := by fourth_kernel_rfl

theorem sound74 (v : ℕ) : q74 v = eval read l74 v := by
  change (if v < 157609 then read v else q73 v - 397 * (q73 (v / 397) - 13490)) =
    (if v < 157609 then read v else eval read l73 v - 397 * (eval read l73 (v / 397) - read 396))
  rw [← sound73 v, ← sound73 (v / 397), prefix74]

theorem step74 {a b total : ℕ} (lhs : q73 1865955979 = a) (rhs : q73 (1865955979 / 397) = b)
    (value : a - 397 * (b - 13490) = total) : q74 1865955979 = total := by
  simpa only [q74, if_neg (by decide : ¬ 1865955979 < 157609), lhs, rhs] using value

private theorem prefix75 : read 400 = 13887 := by fourth_kernel_rfl

theorem sound75 (v : ℕ) : q75 v = eval read l75 v := by
  change (if v < 160801 then read v else q74 v - 401 * (q74 (v / 401) - 13887)) =
    (if v < 160801 then read v else eval read l74 v - 401 * (eval read l74 (v / 401) - read 400))
  rw [← sound74 v, ← sound74 (v / 401), prefix75]

theorem step75 {a b total : ℕ} (lhs : q74 1865955979 = a) (rhs : q74 (1865955979 / 401) = b)
    (value : a - 401 * (b - 13887) = total) : q75 1865955979 = total := by
  simpa only [q75, if_neg (by decide : ¬ 1865955979 < 160801), lhs, rhs] using value

private theorem prefix76 : read 408 = 14288 := by fourth_kernel_rfl

theorem sound76 (v : ℕ) : q76 v = eval read l76 v := by
  change (if v < 167281 then read v else q75 v - 409 * (q75 (v / 409) - 14288)) =
    (if v < 167281 then read v else eval read l75 v - 409 * (eval read l75 (v / 409) - read 408))
  rw [← sound75 v, ← sound75 (v / 409), prefix76]

theorem step76 {a b total : ℕ} (lhs : q75 1865955979 = a) (rhs : q75 (1865955979 / 409) = b)
    (value : a - 409 * (b - 14288) = total) : q76 1865955979 = total := by
  simpa only [q76, if_neg (by decide : ¬ 1865955979 < 167281), lhs, rhs] using value

private theorem prefix77 : read 418 = 14697 := by fourth_kernel_rfl

theorem sound77 (v : ℕ) : q77 v = eval read l77 v := by
  change (if v < 175561 then read v else q76 v - 419 * (q76 (v / 419) - 14697)) =
    (if v < 175561 then read v else eval read l76 v - 419 * (eval read l76 (v / 419) - read 418))
  rw [← sound76 v, ← sound76 (v / 419), prefix77]

theorem step77 {a b total : ℕ} (lhs : q76 1865955979 = a) (rhs : q76 (1865955979 / 419) = b)
    (value : a - 419 * (b - 14697) = total) : q77 1865955979 = total := by
  simpa only [q77, if_neg (by decide : ¬ 1865955979 < 175561), lhs, rhs] using value

private theorem prefix78 : read 420 = 15116 := by fourth_kernel_rfl

theorem sound78 (v : ℕ) : q78 v = eval read l78 v := by
  change (if v < 177241 then read v else q77 v - 421 * (q77 (v / 421) - 15116)) =
    (if v < 177241 then read v else eval read l77 v - 421 * (eval read l77 (v / 421) - read 420))
  rw [← sound77 v, ← sound77 (v / 421), prefix78]

theorem step78 {a b total : ℕ} (lhs : q77 1865955979 = a) (rhs : q77 (1865955979 / 421) = b)
    (value : a - 421 * (b - 15116) = total) : q78 1865955979 = total := by
  simpa only [q78, if_neg (by decide : ¬ 1865955979 < 177241), lhs, rhs] using value

private theorem prefix79 : read 430 = 15537 := by fourth_kernel_rfl

theorem sound79 (v : ℕ) : q79 v = eval read l79 v := by
  change (if v < 185761 then read v else q78 v - 431 * (q78 (v / 431) - 15537)) =
    (if v < 185761 then read v else eval read l78 v - 431 * (eval read l78 (v / 431) - read 430))
  rw [← sound78 v, ← sound78 (v / 431), prefix79]

theorem step79 {a b total : ℕ} (lhs : q78 1865955979 = a) (rhs : q78 (1865955979 / 431) = b)
    (value : a - 431 * (b - 15537) = total) : q79 1865955979 = total := by
  simpa only [q79, if_neg (by decide : ¬ 1865955979 < 185761), lhs, rhs] using value

private theorem prefix80 : read 432 = 15968 := by fourth_kernel_rfl

theorem sound80 (v : ℕ) : q80 v = eval read l80 v := by
  change (if v < 187489 then read v else q79 v - 433 * (q79 (v / 433) - 15968)) =
    (if v < 187489 then read v else eval read l79 v - 433 * (eval read l79 (v / 433) - read 432))
  rw [← sound79 v, ← sound79 (v / 433), prefix80]

theorem step80 {a b total : ℕ} (lhs : q79 1865955979 = a) (rhs : q79 (1865955979 / 433) = b)
    (value : a - 433 * (b - 15968) = total) : q80 1865955979 = total := by
  simpa only [q80, if_neg (by decide : ¬ 1865955979 < 187489), lhs, rhs] using value

private theorem prefix81 : read 438 = 16401 := by fourth_kernel_rfl

theorem sound81 (v : ℕ) : q81 v = eval read l81 v := by
  change (if v < 192721 then read v else q80 v - 439 * (q80 (v / 439) - 16401)) =
    (if v < 192721 then read v else eval read l80 v - 439 * (eval read l80 (v / 439) - read 438))
  rw [← sound80 v, ← sound80 (v / 439), prefix81]

theorem step81 {a b total : ℕ} (lhs : q80 1865955979 = a) (rhs : q80 (1865955979 / 439) = b)
    (value : a - 439 * (b - 16401) = total) : q81 1865955979 = total := by
  simpa only [q81, if_neg (by decide : ¬ 1865955979 < 192721), lhs, rhs] using value

private theorem prefix82 : read 442 = 16840 := by fourth_kernel_rfl

theorem sound82 (v : ℕ) : q82 v = eval read l82 v := by
  change (if v < 196249 then read v else q81 v - 443 * (q81 (v / 443) - 16840)) =
    (if v < 196249 then read v else eval read l81 v - 443 * (eval read l81 (v / 443) - read 442))
  rw [← sound81 v, ← sound81 (v / 443), prefix82]

theorem step82 {a b total : ℕ} (lhs : q81 1865955979 = a) (rhs : q81 (1865955979 / 443) = b)
    (value : a - 443 * (b - 16840) = total) : q82 1865955979 = total := by
  simpa only [q82, if_neg (by decide : ¬ 1865955979 < 196249), lhs, rhs] using value

private theorem prefix83 : read 448 = 17283 := by fourth_kernel_rfl

theorem sound83 (v : ℕ) : q83 v = eval read l83 v := by
  change (if v < 201601 then read v else q82 v - 449 * (q82 (v / 449) - 17283)) =
    (if v < 201601 then read v else eval read l82 v - 449 * (eval read l82 (v / 449) - read 448))
  rw [← sound82 v, ← sound82 (v / 449), prefix83]

theorem step83 {a b total : ℕ} (lhs : q82 1865955979 = a) (rhs : q82 (1865955979 / 449) = b)
    (value : a - 449 * (b - 17283) = total) : q83 1865955979 = total := by
  simpa only [q83, if_neg (by decide : ¬ 1865955979 < 201601), lhs, rhs] using value

private theorem prefix84 : read 456 = 17732 := by fourth_kernel_rfl

theorem sound84 (v : ℕ) : q84 v = eval read l84 v := by
  change (if v < 208849 then read v else q83 v - 457 * (q83 (v / 457) - 17732)) =
    (if v < 208849 then read v else eval read l83 v - 457 * (eval read l83 (v / 457) - read 456))
  rw [← sound83 v, ← sound83 (v / 457), prefix84]

theorem step84 {a b total : ℕ} (lhs : q83 1865955979 = a) (rhs : q83 (1865955979 / 457) = b)
    (value : a - 457 * (b - 17732) = total) : q84 1865955979 = total := by
  simpa only [q84, if_neg (by decide : ¬ 1865955979 < 208849), lhs, rhs] using value

private theorem prefix85 : read 460 = 18189 := by fourth_kernel_rfl

theorem sound85 (v : ℕ) : q85 v = eval read l85 v := by
  change (if v < 212521 then read v else q84 v - 461 * (q84 (v / 461) - 18189)) =
    (if v < 212521 then read v else eval read l84 v - 461 * (eval read l84 (v / 461) - read 460))
  rw [← sound84 v, ← sound84 (v / 461), prefix85]

theorem step85 {a b total : ℕ} (lhs : q84 1865955979 = a) (rhs : q84 (1865955979 / 461) = b)
    (value : a - 461 * (b - 18189) = total) : q85 1865955979 = total := by
  simpa only [q85, if_neg (by decide : ¬ 1865955979 < 212521), lhs, rhs] using value

private theorem prefix86 : read 462 = 18650 := by fourth_kernel_rfl

theorem sound86 (v : ℕ) : q86 v = eval read l86 v := by
  change (if v < 214369 then read v else q85 v - 463 * (q85 (v / 463) - 18650)) =
    (if v < 214369 then read v else eval read l85 v - 463 * (eval read l85 (v / 463) - read 462))
  rw [← sound85 v, ← sound85 (v / 463), prefix86]

theorem step86 {a b total : ℕ} (lhs : q85 1865955979 = a) (rhs : q85 (1865955979 / 463) = b)
    (value : a - 463 * (b - 18650) = total) : q86 1865955979 = total := by
  simpa only [q86, if_neg (by decide : ¬ 1865955979 < 214369), lhs, rhs] using value

private theorem prefix87 : read 466 = 19113 := by fourth_kernel_rfl

theorem sound87 (v : ℕ) : q87 v = eval read l87 v := by
  change (if v < 218089 then read v else q86 v - 467 * (q86 (v / 467) - 19113)) =
    (if v < 218089 then read v else eval read l86 v - 467 * (eval read l86 (v / 467) - read 466))
  rw [← sound86 v, ← sound86 (v / 467), prefix87]

theorem step87 {a b total : ℕ} (lhs : q86 1865955979 = a) (rhs : q86 (1865955979 / 467) = b)
    (value : a - 467 * (b - 19113) = total) : q87 1865955979 = total := by
  simpa only [q87, if_neg (by decide : ¬ 1865955979 < 218089), lhs, rhs] using value

private theorem prefix88 : read 478 = 19580 := by fourth_kernel_rfl

theorem sound88 (v : ℕ) : q88 v = eval read l88 v := by
  change (if v < 229441 then read v else q87 v - 479 * (q87 (v / 479) - 19580)) =
    (if v < 229441 then read v else eval read l87 v - 479 * (eval read l87 (v / 479) - read 478))
  rw [← sound87 v, ← sound87 (v / 479), prefix88]

theorem step88 {a b total : ℕ} (lhs : q87 1865955979 = a) (rhs : q87 (1865955979 / 479) = b)
    (value : a - 479 * (b - 19580) = total) : q88 1865955979 = total := by
  simpa only [q88, if_neg (by decide : ¬ 1865955979 < 229441), lhs, rhs] using value

private theorem prefix89 : read 486 = 20059 := by fourth_kernel_rfl

theorem sound89 (v : ℕ) : q89 v = eval read l89 v := by
  change (if v < 237169 then read v else q88 v - 487 * (q88 (v / 487) - 20059)) =
    (if v < 237169 then read v else eval read l88 v - 487 * (eval read l88 (v / 487) - read 486))
  rw [← sound88 v, ← sound88 (v / 487), prefix89]

theorem step89 {a b total : ℕ} (lhs : q88 1865955979 = a) (rhs : q88 (1865955979 / 487) = b)
    (value : a - 487 * (b - 20059) = total) : q89 1865955979 = total := by
  simpa only [q89, if_neg (by decide : ¬ 1865955979 < 237169), lhs, rhs] using value

private theorem prefix90 : read 490 = 20546 := by fourth_kernel_rfl

theorem sound90 (v : ℕ) : q90 v = eval read l90 v := by
  change (if v < 241081 then read v else q89 v - 491 * (q89 (v / 491) - 20546)) =
    (if v < 241081 then read v else eval read l89 v - 491 * (eval read l89 (v / 491) - read 490))
  rw [← sound89 v, ← sound89 (v / 491), prefix90]

theorem step90 {a b total : ℕ} (lhs : q89 1865955979 = a) (rhs : q89 (1865955979 / 491) = b)
    (value : a - 491 * (b - 20546) = total) : q90 1865955979 = total := by
  simpa only [q90, if_neg (by decide : ¬ 1865955979 < 241081), lhs, rhs] using value

private theorem prefix91 : read 498 = 21037 := by fourth_kernel_rfl

theorem sound91 (v : ℕ) : q91 v = eval read l91 v := by
  change (if v < 249001 then read v else q90 v - 499 * (q90 (v / 499) - 21037)) =
    (if v < 249001 then read v else eval read l90 v - 499 * (eval read l90 (v / 499) - read 498))
  rw [← sound90 v, ← sound90 (v / 499), prefix91]

theorem step91 {a b total : ℕ} (lhs : q90 1865955979 = a) (rhs : q90 (1865955979 / 499) = b)
    (value : a - 499 * (b - 21037) = total) : q91 1865955979 = total := by
  simpa only [q91, if_neg (by decide : ¬ 1865955979 < 249001), lhs, rhs] using value

private theorem prefix92 : read 502 = 21536 := by fourth_kernel_rfl

theorem sound92 (v : ℕ) : q92 v = eval read l92 v := by
  change (if v < 253009 then read v else q91 v - 503 * (q91 (v / 503) - 21536)) =
    (if v < 253009 then read v else eval read l91 v - 503 * (eval read l91 (v / 503) - read 502))
  rw [← sound91 v, ← sound91 (v / 503), prefix92]

theorem step92 {a b total : ℕ} (lhs : q91 1865955979 = a) (rhs : q91 (1865955979 / 503) = b)
    (value : a - 503 * (b - 21536) = total) : q92 1865955979 = total := by
  simpa only [q92, if_neg (by decide : ¬ 1865955979 < 253009), lhs, rhs] using value

private theorem prefix93 : read 508 = 22039 := by fourth_kernel_rfl

theorem sound93 (v : ℕ) : q93 v = eval read l93 v := by
  change (if v < 259081 then read v else q92 v - 509 * (q92 (v / 509) - 22039)) =
    (if v < 259081 then read v else eval read l92 v - 509 * (eval read l92 (v / 509) - read 508))
  rw [← sound92 v, ← sound92 (v / 509), prefix93]

theorem step93 {a b total : ℕ} (lhs : q92 1865955979 = a) (rhs : q92 (1865955979 / 509) = b)
    (value : a - 509 * (b - 22039) = total) : q93 1865955979 = total := by
  simpa only [q93, if_neg (by decide : ¬ 1865955979 < 259081), lhs, rhs] using value

private theorem prefix94 : read 520 = 22548 := by fourth_kernel_rfl

theorem sound94 (v : ℕ) : q94 v = eval read l94 v := by
  change (if v < 271441 then read v else q93 v - 521 * (q93 (v / 521) - 22548)) =
    (if v < 271441 then read v else eval read l93 v - 521 * (eval read l93 (v / 521) - read 520))
  rw [← sound93 v, ← sound93 (v / 521), prefix94]

theorem step94 {a b total : ℕ} (lhs : q93 1865955979 = a) (rhs : q93 (1865955979 / 521) = b)
    (value : a - 521 * (b - 22548) = total) : q94 1865955979 = total := by
  simpa only [q94, if_neg (by decide : ¬ 1865955979 < 271441), lhs, rhs] using value

private theorem prefix95 : read 522 = 23069 := by fourth_kernel_rfl

theorem sound95 (v : ℕ) : q95 v = eval read l95 v := by
  change (if v < 273529 then read v else q94 v - 523 * (q94 (v / 523) - 23069)) =
    (if v < 273529 then read v else eval read l94 v - 523 * (eval read l94 (v / 523) - read 522))
  rw [← sound94 v, ← sound94 (v / 523), prefix95]

theorem step95 {a b total : ℕ} (lhs : q94 1865955979 = a) (rhs : q94 (1865955979 / 523) = b)
    (value : a - 523 * (b - 23069) = total) : q95 1865955979 = total := by
  simpa only [q95, if_neg (by decide : ¬ 1865955979 < 273529), lhs, rhs] using value

private theorem prefix96 : read 540 = 23592 := by fourth_kernel_rfl

theorem sound96 (v : ℕ) : q96 v = eval read l96 v := by
  change (if v < 292681 then read v else q95 v - 541 * (q95 (v / 541) - 23592)) =
    (if v < 292681 then read v else eval read l95 v - 541 * (eval read l95 (v / 541) - read 540))
  rw [← sound95 v, ← sound95 (v / 541), prefix96]

theorem step96 {a b total : ℕ} (lhs : q95 1865955979 = a) (rhs : q95 (1865955979 / 541) = b)
    (value : a - 541 * (b - 23592) = total) : q96 1865955979 = total := by
  simpa only [q96, if_neg (by decide : ¬ 1865955979 < 292681), lhs, rhs] using value

private theorem prefix97 : read 546 = 24133 := by fourth_kernel_rfl

theorem sound97 (v : ℕ) : q97 v = eval read l97 v := by
  change (if v < 299209 then read v else q96 v - 547 * (q96 (v / 547) - 24133)) =
    (if v < 299209 then read v else eval read l96 v - 547 * (eval read l96 (v / 547) - read 546))
  rw [← sound96 v, ← sound96 (v / 547), prefix97]

theorem step97 {a b total : ℕ} (lhs : q96 1865955979 = a) (rhs : q96 (1865955979 / 547) = b)
    (value : a - 547 * (b - 24133) = total) : q97 1865955979 = total := by
  simpa only [q97, if_neg (by decide : ¬ 1865955979 < 299209), lhs, rhs] using value

private theorem prefix98 : read 556 = 24680 := by fourth_kernel_rfl

theorem sound98 (v : ℕ) : q98 v = eval read l98 v := by
  change (if v < 310249 then read v else q97 v - 557 * (q97 (v / 557) - 24680)) =
    (if v < 310249 then read v else eval read l97 v - 557 * (eval read l97 (v / 557) - read 556))
  rw [← sound97 v, ← sound97 (v / 557), prefix98]

theorem step98 {a b total : ℕ} (lhs : q97 1865955979 = a) (rhs : q97 (1865955979 / 557) = b)
    (value : a - 557 * (b - 24680) = total) : q98 1865955979 = total := by
  simpa only [q98, if_neg (by decide : ¬ 1865955979 < 310249), lhs, rhs] using value

private theorem prefix99 : read 562 = 25237 := by fourth_kernel_rfl

theorem sound99 (v : ℕ) : q99 v = eval read l99 v := by
  change (if v < 316969 then read v else q98 v - 563 * (q98 (v / 563) - 25237)) =
    (if v < 316969 then read v else eval read l98 v - 563 * (eval read l98 (v / 563) - read 562))
  rw [← sound98 v, ← sound98 (v / 563), prefix99]

theorem step99 {a b total : ℕ} (lhs : q98 1865955979 = a) (rhs : q98 (1865955979 / 563) = b)
    (value : a - 563 * (b - 25237) = total) : q99 1865955979 = total := by
  simpa only [q99, if_neg (by decide : ¬ 1865955979 < 316969), lhs, rhs] using value

private theorem prefix100 : read 568 = 25800 := by fourth_kernel_rfl

theorem sound100 (v : ℕ) : q100 v = eval read l100 v := by
  change (if v < 323761 then read v else q99 v - 569 * (q99 (v / 569) - 25800)) =
    (if v < 323761 then read v else eval read l99 v - 569 * (eval read l99 (v / 569) - read 568))
  rw [← sound99 v, ← sound99 (v / 569), prefix100]

theorem step100 {a b total : ℕ} (lhs : q99 1865955979 = a) (rhs : q99 (1865955979 / 569) = b)
    (value : a - 569 * (b - 25800) = total) : q100 1865955979 = total := by
  simpa only [q100, if_neg (by decide : ¬ 1865955979 < 323761), lhs, rhs] using value

private theorem prefix101 : read 570 = 26369 := by fourth_kernel_rfl

theorem sound101 (v : ℕ) : q101 v = eval read l101 v := by
  change (if v < 326041 then read v else q100 v - 571 * (q100 (v / 571) - 26369)) =
    (if v < 326041 then read v else eval read l100 v - 571 * (eval read l100 (v / 571) - read 570))
  rw [← sound100 v, ← sound100 (v / 571), prefix101]

theorem step101 {a b total : ℕ} (lhs : q100 1865955979 = a) (rhs : q100 (1865955979 / 571) = b)
    (value : a - 571 * (b - 26369) = total) : q101 1865955979 = total := by
  simpa only [q101, if_neg (by decide : ¬ 1865955979 < 326041), lhs, rhs] using value

private theorem prefix102 : read 576 = 26940 := by fourth_kernel_rfl

theorem sound102 (v : ℕ) : q102 v = eval read l102 v := by
  change (if v < 332929 then read v else q101 v - 577 * (q101 (v / 577) - 26940)) =
    (if v < 332929 then read v else eval read l101 v - 577 * (eval read l101 (v / 577) - read 576))
  rw [← sound101 v, ← sound101 (v / 577), prefix102]

theorem step102 {a b total : ℕ} (lhs : q101 1865955979 = a) (rhs : q101 (1865955979 / 577) = b)
    (value : a - 577 * (b - 26940) = total) : q102 1865955979 = total := by
  simpa only [q102, if_neg (by decide : ¬ 1865955979 < 332929), lhs, rhs] using value

private theorem prefix103 : read 586 = 27517 := by fourth_kernel_rfl

theorem sound103 (v : ℕ) : q103 v = eval read l103 v := by
  change (if v < 344569 then read v else q102 v - 587 * (q102 (v / 587) - 27517)) =
    (if v < 344569 then read v else eval read l102 v - 587 * (eval read l102 (v / 587) - read 586))
  rw [← sound102 v, ← sound102 (v / 587), prefix103]

theorem step103 {a b total : ℕ} (lhs : q102 1865955979 = a) (rhs : q102 (1865955979 / 587) = b)
    (value : a - 587 * (b - 27517) = total) : q103 1865955979 = total := by
  simpa only [q103, if_neg (by decide : ¬ 1865955979 < 344569), lhs, rhs] using value

private theorem prefix104 : read 592 = 28104 := by fourth_kernel_rfl

theorem sound104 (v : ℕ) : q104 v = eval read l104 v := by
  change (if v < 351649 then read v else q103 v - 593 * (q103 (v / 593) - 28104)) =
    (if v < 351649 then read v else eval read l103 v - 593 * (eval read l103 (v / 593) - read 592))
  rw [← sound103 v, ← sound103 (v / 593), prefix104]

theorem step104 {a b total : ℕ} (lhs : q103 1865955979 = a) (rhs : q103 (1865955979 / 593) = b)
    (value : a - 593 * (b - 28104) = total) : q104 1865955979 = total := by
  simpa only [q104, if_neg (by decide : ¬ 1865955979 < 351649), lhs, rhs] using value

private theorem prefix105 : read 598 = 28697 := by fourth_kernel_rfl

theorem sound105 (v : ℕ) : q105 v = eval read l105 v := by
  change (if v < 358801 then read v else q104 v - 599 * (q104 (v / 599) - 28697)) =
    (if v < 358801 then read v else eval read l104 v - 599 * (eval read l104 (v / 599) - read 598))
  rw [← sound104 v, ← sound104 (v / 599), prefix105]

theorem step105 {a b total : ℕ} (lhs : q104 1865955979 = a) (rhs : q104 (1865955979 / 599) = b)
    (value : a - 599 * (b - 28697) = total) : q105 1865955979 = total := by
  simpa only [q105, if_neg (by decide : ¬ 1865955979 < 358801), lhs, rhs] using value

private theorem prefix106 : read 600 = 29296 := by fourth_kernel_rfl

theorem sound106 (v : ℕ) : q106 v = eval read l106 v := by
  change (if v < 361201 then read v else q105 v - 601 * (q105 (v / 601) - 29296)) =
    (if v < 361201 then read v else eval read l105 v - 601 * (eval read l105 (v / 601) - read 600))
  rw [← sound105 v, ← sound105 (v / 601), prefix106]

theorem step106 {a b total : ℕ} (lhs : q105 1865955979 = a) (rhs : q105 (1865955979 / 601) = b)
    (value : a - 601 * (b - 29296) = total) : q106 1865955979 = total := by
  simpa only [q106, if_neg (by decide : ¬ 1865955979 < 361201), lhs, rhs] using value

private theorem prefix107 : read 606 = 29897 := by fourth_kernel_rfl

theorem sound107 (v : ℕ) : q107 v = eval read l107 v := by
  change (if v < 368449 then read v else q106 v - 607 * (q106 (v / 607) - 29897)) =
    (if v < 368449 then read v else eval read l106 v - 607 * (eval read l106 (v / 607) - read 606))
  rw [← sound106 v, ← sound106 (v / 607), prefix107]

theorem step107 {a b total : ℕ} (lhs : q106 1865955979 = a) (rhs : q106 (1865955979 / 607) = b)
    (value : a - 607 * (b - 29897) = total) : q107 1865955979 = total := by
  simpa only [q107, if_neg (by decide : ¬ 1865955979 < 368449), lhs, rhs] using value

private theorem prefix108 : read 612 = 30504 := by fourth_kernel_rfl

theorem sound108 (v : ℕ) : q108 v = eval read l108 v := by
  change (if v < 375769 then read v else q107 v - 613 * (q107 (v / 613) - 30504)) =
    (if v < 375769 then read v else eval read l107 v - 613 * (eval read l107 (v / 613) - read 612))
  rw [← sound107 v, ← sound107 (v / 613), prefix108]

theorem step108 {a b total : ℕ} (lhs : q107 1865955979 = a) (rhs : q107 (1865955979 / 613) = b)
    (value : a - 613 * (b - 30504) = total) : q108 1865955979 = total := by
  simpa only [q108, if_neg (by decide : ¬ 1865955979 < 375769), lhs, rhs] using value

private theorem prefix109 : read 616 = 31117 := by fourth_kernel_rfl

theorem sound109 (v : ℕ) : q109 v = eval read l109 v := by
  change (if v < 380689 then read v else q108 v - 617 * (q108 (v / 617) - 31117)) =
    (if v < 380689 then read v else eval read l108 v - 617 * (eval read l108 (v / 617) - read 616))
  rw [← sound108 v, ← sound108 (v / 617), prefix109]

theorem step109 {a b total : ℕ} (lhs : q108 1865955979 = a) (rhs : q108 (1865955979 / 617) = b)
    (value : a - 617 * (b - 31117) = total) : q109 1865955979 = total := by
  simpa only [q109, if_neg (by decide : ¬ 1865955979 < 380689), lhs, rhs] using value

private theorem prefix110 : read 618 = 31734 := by fourth_kernel_rfl

theorem sound110 (v : ℕ) : q110 v = eval read l110 v := by
  change (if v < 383161 then read v else q109 v - 619 * (q109 (v / 619) - 31734)) =
    (if v < 383161 then read v else eval read l109 v - 619 * (eval read l109 (v / 619) - read 618))
  rw [← sound109 v, ← sound109 (v / 619), prefix110]

theorem step110 {a b total : ℕ} (lhs : q109 1865955979 = a) (rhs : q109 (1865955979 / 619) = b)
    (value : a - 619 * (b - 31734) = total) : q110 1865955979 = total := by
  simpa only [q110, if_neg (by decide : ¬ 1865955979 < 383161), lhs, rhs] using value

private theorem prefix111 : read 630 = 32353 := by fourth_kernel_rfl

theorem sound111 (v : ℕ) : q111 v = eval read l111 v := by
  change (if v < 398161 then read v else q110 v - 631 * (q110 (v / 631) - 32353)) =
    (if v < 398161 then read v else eval read l110 v - 631 * (eval read l110 (v / 631) - read 630))
  rw [← sound110 v, ← sound110 (v / 631), prefix111]

theorem step111 {a b total : ℕ} (lhs : q110 1865955979 = a) (rhs : q110 (1865955979 / 631) = b)
    (value : a - 631 * (b - 32353) = total) : q111 1865955979 = total := by
  simpa only [q111, if_neg (by decide : ¬ 1865955979 < 398161), lhs, rhs] using value

private theorem prefix112 : read 640 = 32984 := by fourth_kernel_rfl

theorem sound112 (v : ℕ) : q112 v = eval read l112 v := by
  change (if v < 410881 then read v else q111 v - 641 * (q111 (v / 641) - 32984)) =
    (if v < 410881 then read v else eval read l111 v - 641 * (eval read l111 (v / 641) - read 640))
  rw [← sound111 v, ← sound111 (v / 641), prefix112]

theorem step112 {a b total : ℕ} (lhs : q111 1865955979 = a) (rhs : q111 (1865955979 / 641) = b)
    (value : a - 641 * (b - 32984) = total) : q112 1865955979 = total := by
  simpa only [q112, if_neg (by decide : ¬ 1865955979 < 410881), lhs, rhs] using value

private theorem prefix113 : read 642 = 33625 := by fourth_kernel_rfl

theorem sound113 (v : ℕ) : q113 v = eval read l113 v := by
  change (if v < 413449 then read v else q112 v - 643 * (q112 (v / 643) - 33625)) =
    (if v < 413449 then read v else eval read l112 v - 643 * (eval read l112 (v / 643) - read 642))
  rw [← sound112 v, ← sound112 (v / 643), prefix113]

theorem step113 {a b total : ℕ} (lhs : q112 1865955979 = a) (rhs : q112 (1865955979 / 643) = b)
    (value : a - 643 * (b - 33625) = total) : q113 1865955979 = total := by
  simpa only [q113, if_neg (by decide : ¬ 1865955979 < 413449), lhs, rhs] using value

private theorem prefix114 : read 646 = 34268 := by fourth_kernel_rfl

theorem sound114 (v : ℕ) : q114 v = eval read l114 v := by
  change (if v < 418609 then read v else q113 v - 647 * (q113 (v / 647) - 34268)) =
    (if v < 418609 then read v else eval read l113 v - 647 * (eval read l113 (v / 647) - read 646))
  rw [← sound113 v, ← sound113 (v / 647), prefix114]

theorem step114 {a b total : ℕ} (lhs : q113 1865955979 = a) (rhs : q113 (1865955979 / 647) = b)
    (value : a - 647 * (b - 34268) = total) : q114 1865955979 = total := by
  simpa only [q114, if_neg (by decide : ¬ 1865955979 < 418609), lhs, rhs] using value

private theorem prefix115 : read 652 = 34915 := by fourth_kernel_rfl

theorem sound115 (v : ℕ) : q115 v = eval read l115 v := by
  change (if v < 426409 then read v else q114 v - 653 * (q114 (v / 653) - 34915)) =
    (if v < 426409 then read v else eval read l114 v - 653 * (eval read l114 (v / 653) - read 652))
  rw [← sound114 v, ← sound114 (v / 653), prefix115]

theorem step115 {a b total : ℕ} (lhs : q114 1865955979 = a) (rhs : q114 (1865955979 / 653) = b)
    (value : a - 653 * (b - 34915) = total) : q115 1865955979 = total := by
  simpa only [q115, if_neg (by decide : ¬ 1865955979 < 426409), lhs, rhs] using value

private theorem prefix116 : read 658 = 35568 := by fourth_kernel_rfl

theorem sound116 (v : ℕ) : q116 v = eval read l116 v := by
  change (if v < 434281 then read v else q115 v - 659 * (q115 (v / 659) - 35568)) =
    (if v < 434281 then read v else eval read l115 v - 659 * (eval read l115 (v / 659) - read 658))
  rw [← sound115 v, ← sound115 (v / 659), prefix116]

theorem step116 {a b total : ℕ} (lhs : q115 1865955979 = a) (rhs : q115 (1865955979 / 659) = b)
    (value : a - 659 * (b - 35568) = total) : q116 1865955979 = total := by
  simpa only [q116, if_neg (by decide : ¬ 1865955979 < 434281), lhs, rhs] using value

private theorem prefix117 : read 660 = 36227 := by fourth_kernel_rfl

theorem sound117 (v : ℕ) : q117 v = eval read l117 v := by
  change (if v < 436921 then read v else q116 v - 661 * (q116 (v / 661) - 36227)) =
    (if v < 436921 then read v else eval read l116 v - 661 * (eval read l116 (v / 661) - read 660))
  rw [← sound116 v, ← sound116 (v / 661), prefix117]

theorem step117 {a b total : ℕ} (lhs : q116 1865955979 = a) (rhs : q116 (1865955979 / 661) = b)
    (value : a - 661 * (b - 36227) = total) : q117 1865955979 = total := by
  simpa only [q117, if_neg (by decide : ¬ 1865955979 < 436921), lhs, rhs] using value

private theorem prefix118 : read 672 = 36888 := by fourth_kernel_rfl

theorem sound118 (v : ℕ) : q118 v = eval read l118 v := by
  change (if v < 452929 then read v else q117 v - 673 * (q117 (v / 673) - 36888)) =
    (if v < 452929 then read v else eval read l117 v - 673 * (eval read l117 (v / 673) - read 672))
  rw [← sound117 v, ← sound117 (v / 673), prefix118]

theorem step118 {a b total : ℕ} (lhs : q117 1865955979 = a) (rhs : q117 (1865955979 / 673) = b)
    (value : a - 673 * (b - 36888) = total) : q118 1865955979 = total := by
  simpa only [q118, if_neg (by decide : ¬ 1865955979 < 452929), lhs, rhs] using value

private theorem prefix119 : read 676 = 37561 := by fourth_kernel_rfl

theorem sound119 (v : ℕ) : q119 v = eval read l119 v := by
  change (if v < 458329 then read v else q118 v - 677 * (q118 (v / 677) - 37561)) =
    (if v < 458329 then read v else eval read l118 v - 677 * (eval read l118 (v / 677) - read 676))
  rw [← sound118 v, ← sound118 (v / 677), prefix119]

theorem step119 {a b total : ℕ} (lhs : q118 1865955979 = a) (rhs : q118 (1865955979 / 677) = b)
    (value : a - 677 * (b - 37561) = total) : q119 1865955979 = total := by
  simpa only [q119, if_neg (by decide : ¬ 1865955979 < 458329), lhs, rhs] using value

private theorem prefix120 : read 682 = 38238 := by fourth_kernel_rfl

theorem sound120 (v : ℕ) : q120 v = eval read l120 v := by
  change (if v < 466489 then read v else q119 v - 683 * (q119 (v / 683) - 38238)) =
    (if v < 466489 then read v else eval read l119 v - 683 * (eval read l119 (v / 683) - read 682))
  rw [← sound119 v, ← sound119 (v / 683), prefix120]

theorem step120 {a b total : ℕ} (lhs : q119 1865955979 = a) (rhs : q119 (1865955979 / 683) = b)
    (value : a - 683 * (b - 38238) = total) : q120 1865955979 = total := by
  simpa only [q120, if_neg (by decide : ¬ 1865955979 < 466489), lhs, rhs] using value

private theorem prefix121 : read 690 = 38921 := by fourth_kernel_rfl

theorem sound121 (v : ℕ) : q121 v = eval read l121 v := by
  change (if v < 477481 then read v else q120 v - 691 * (q120 (v / 691) - 38921)) =
    (if v < 477481 then read v else eval read l120 v - 691 * (eval read l120 (v / 691) - read 690))
  rw [← sound120 v, ← sound120 (v / 691), prefix121]

theorem step121 {a b total : ℕ} (lhs : q120 1865955979 = a) (rhs : q120 (1865955979 / 691) = b)
    (value : a - 691 * (b - 38921) = total) : q121 1865955979 = total := by
  simpa only [q121, if_neg (by decide : ¬ 1865955979 < 477481), lhs, rhs] using value

private theorem prefix122 : read 700 = 39612 := by fourth_kernel_rfl

theorem sound122 (v : ℕ) : q122 v = eval read l122 v := by
  change (if v < 491401 then read v else q121 v - 701 * (q121 (v / 701) - 39612)) =
    (if v < 491401 then read v else eval read l121 v - 701 * (eval read l121 (v / 701) - read 700))
  rw [← sound121 v, ← sound121 (v / 701), prefix122]

theorem step122 {a b total : ℕ} (lhs : q121 1865955979 = a) (rhs : q121 (1865955979 / 701) = b)
    (value : a - 701 * (b - 39612) = total) : q122 1865955979 = total := by
  simpa only [q122, if_neg (by decide : ¬ 1865955979 < 491401), lhs, rhs] using value

private theorem prefix123 : read 708 = 40313 := by fourth_kernel_rfl

theorem sound123 (v : ℕ) : q123 v = eval read l123 v := by
  change (if v < 502681 then read v else q122 v - 709 * (q122 (v / 709) - 40313)) =
    (if v < 502681 then read v else eval read l122 v - 709 * (eval read l122 (v / 709) - read 708))
  rw [← sound122 v, ← sound122 (v / 709), prefix123]

theorem step123 {a b total : ℕ} (lhs : q122 1865955979 = a) (rhs : q122 (1865955979 / 709) = b)
    (value : a - 709 * (b - 40313) = total) : q123 1865955979 = total := by
  simpa only [q123, if_neg (by decide : ¬ 1865955979 < 502681), lhs, rhs] using value

private theorem prefix124 : read 718 = 41022 := by fourth_kernel_rfl

theorem sound124 (v : ℕ) : q124 v = eval read l124 v := by
  change (if v < 516961 then read v else q123 v - 719 * (q123 (v / 719) - 41022)) =
    (if v < 516961 then read v else eval read l123 v - 719 * (eval read l123 (v / 719) - read 718))
  rw [← sound123 v, ← sound123 (v / 719), prefix124]

theorem step124 {a b total : ℕ} (lhs : q123 1865955979 = a) (rhs : q123 (1865955979 / 719) = b)
    (value : a - 719 * (b - 41022) = total) : q124 1865955979 = total := by
  simpa only [q124, if_neg (by decide : ¬ 1865955979 < 516961), lhs, rhs] using value

private theorem prefix125 : read 726 = 41741 := by fourth_kernel_rfl

theorem sound125 (v : ℕ) : q125 v = eval read l125 v := by
  change (if v < 528529 then read v else q124 v - 727 * (q124 (v / 727) - 41741)) =
    (if v < 528529 then read v else eval read l124 v - 727 * (eval read l124 (v / 727) - read 726))
  rw [← sound124 v, ← sound124 (v / 727), prefix125]

theorem step125 {a b total : ℕ} (lhs : q124 1865955979 = a) (rhs : q124 (1865955979 / 727) = b)
    (value : a - 727 * (b - 41741) = total) : q125 1865955979 = total := by
  simpa only [q125, if_neg (by decide : ¬ 1865955979 < 528529), lhs, rhs] using value

private theorem prefix126 : read 732 = 42468 := by fourth_kernel_rfl

theorem sound126 (v : ℕ) : q126 v = eval read l126 v := by
  change (if v < 537289 then read v else q125 v - 733 * (q125 (v / 733) - 42468)) =
    (if v < 537289 then read v else eval read l125 v - 733 * (eval read l125 (v / 733) - read 732))
  rw [← sound125 v, ← sound125 (v / 733), prefix126]

theorem step126 {a b total : ℕ} (lhs : q125 1865955979 = a) (rhs : q125 (1865955979 / 733) = b)
    (value : a - 733 * (b - 42468) = total) : q126 1865955979 = total := by
  simpa only [q126, if_neg (by decide : ¬ 1865955979 < 537289), lhs, rhs] using value

private theorem prefix127 : read 738 = 43201 := by fourth_kernel_rfl

theorem sound127 (v : ℕ) : q127 v = eval read l127 v := by
  change (if v < 546121 then read v else q126 v - 739 * (q126 (v / 739) - 43201)) =
    (if v < 546121 then read v else eval read l126 v - 739 * (eval read l126 (v / 739) - read 738))
  rw [← sound126 v, ← sound126 (v / 739), prefix127]

theorem step127 {a b total : ℕ} (lhs : q126 1865955979 = a) (rhs : q126 (1865955979 / 739) = b)
    (value : a - 739 * (b - 43201) = total) : q127 1865955979 = total := by
  simpa only [q127, if_neg (by decide : ¬ 1865955979 < 546121), lhs, rhs] using value

private theorem prefix128 : read 742 = 43940 := by fourth_kernel_rfl

theorem sound128 (v : ℕ) : q128 v = eval read l128 v := by
  change (if v < 552049 then read v else q127 v - 743 * (q127 (v / 743) - 43940)) =
    (if v < 552049 then read v else eval read l127 v - 743 * (eval read l127 (v / 743) - read 742))
  rw [← sound127 v, ← sound127 (v / 743), prefix128]

theorem step128 {a b total : ℕ} (lhs : q127 1865955979 = a) (rhs : q127 (1865955979 / 743) = b)
    (value : a - 743 * (b - 43940) = total) : q128 1865955979 = total := by
  simpa only [q128, if_neg (by decide : ¬ 1865955979 < 552049), lhs, rhs] using value

private theorem prefix129 : read 750 = 44683 := by fourth_kernel_rfl

theorem sound129 (v : ℕ) : q129 v = eval read l129 v := by
  change (if v < 564001 then read v else q128 v - 751 * (q128 (v / 751) - 44683)) =
    (if v < 564001 then read v else eval read l128 v - 751 * (eval read l128 (v / 751) - read 750))
  rw [← sound128 v, ← sound128 (v / 751), prefix129]

theorem step129 {a b total : ℕ} (lhs : q128 1865955979 = a) (rhs : q128 (1865955979 / 751) = b)
    (value : a - 751 * (b - 44683) = total) : q129 1865955979 = total := by
  simpa only [q129, if_neg (by decide : ¬ 1865955979 < 564001), lhs, rhs] using value

private theorem prefix130 : read 756 = 45434 := by fourth_kernel_rfl

theorem sound130 (v : ℕ) : q130 v = eval read l130 v := by
  change (if v < 573049 then read v else q129 v - 757 * (q129 (v / 757) - 45434)) =
    (if v < 573049 then read v else eval read l129 v - 757 * (eval read l129 (v / 757) - read 756))
  rw [← sound129 v, ← sound129 (v / 757), prefix130]

theorem step130 {a b total : ℕ} (lhs : q129 1865955979 = a) (rhs : q129 (1865955979 / 757) = b)
    (value : a - 757 * (b - 45434) = total) : q130 1865955979 = total := by
  simpa only [q130, if_neg (by decide : ¬ 1865955979 < 573049), lhs, rhs] using value

private theorem prefix131 : read 760 = 46191 := by fourth_kernel_rfl

theorem sound131 (v : ℕ) : q131 v = eval read l131 v := by
  change (if v < 579121 then read v else q130 v - 761 * (q130 (v / 761) - 46191)) =
    (if v < 579121 then read v else eval read l130 v - 761 * (eval read l130 (v / 761) - read 760))
  rw [← sound130 v, ← sound130 (v / 761), prefix131]

theorem step131 {a b total : ℕ} (lhs : q130 1865955979 = a) (rhs : q130 (1865955979 / 761) = b)
    (value : a - 761 * (b - 46191) = total) : q131 1865955979 = total := by
  simpa only [q131, if_neg (by decide : ¬ 1865955979 < 579121), lhs, rhs] using value

private theorem prefix132 : read 768 = 46952 := by fourth_kernel_rfl

theorem sound132 (v : ℕ) : q132 v = eval read l132 v := by
  change (if v < 591361 then read v else q131 v - 769 * (q131 (v / 769) - 46952)) =
    (if v < 591361 then read v else eval read l131 v - 769 * (eval read l131 (v / 769) - read 768))
  rw [← sound131 v, ← sound131 (v / 769), prefix132]

theorem step132 {a b total : ℕ} (lhs : q131 1865955979 = a) (rhs : q131 (1865955979 / 769) = b)
    (value : a - 769 * (b - 46952) = total) : q132 1865955979 = total := by
  simpa only [q132, if_neg (by decide : ¬ 1865955979 < 591361), lhs, rhs] using value

private theorem prefix133 : read 772 = 47721 := by fourth_kernel_rfl

theorem sound133 (v : ℕ) : q133 v = eval read l133 v := by
  change (if v < 597529 then read v else q132 v - 773 * (q132 (v / 773) - 47721)) =
    (if v < 597529 then read v else eval read l132 v - 773 * (eval read l132 (v / 773) - read 772))
  rw [← sound132 v, ← sound132 (v / 773), prefix133]

theorem step133 {a b total : ℕ} (lhs : q132 1865955979 = a) (rhs : q132 (1865955979 / 773) = b)
    (value : a - 773 * (b - 47721) = total) : q133 1865955979 = total := by
  simpa only [q133, if_neg (by decide : ¬ 1865955979 < 597529), lhs, rhs] using value

private theorem prefix134 : read 786 = 48494 := by fourth_kernel_rfl

theorem sound134 (v : ℕ) : q134 v = eval read l134 v := by
  change (if v < 619369 then read v else q133 v - 787 * (q133 (v / 787) - 48494)) =
    (if v < 619369 then read v else eval read l133 v - 787 * (eval read l133 (v / 787) - read 786))
  rw [← sound133 v, ← sound133 (v / 787), prefix134]

theorem step134 {a b total : ℕ} (lhs : q133 1865955979 = a) (rhs : q133 (1865955979 / 787) = b)
    (value : a - 787 * (b - 48494) = total) : q134 1865955979 = total := by
  simpa only [q134, if_neg (by decide : ¬ 1865955979 < 619369), lhs, rhs] using value

private theorem prefix135 : read 796 = 49281 := by fourth_kernel_rfl

theorem sound135 (v : ℕ) : q135 v = eval read l135 v := by
  change (if v < 635209 then read v else q134 v - 797 * (q134 (v / 797) - 49281)) =
    (if v < 635209 then read v else eval read l134 v - 797 * (eval read l134 (v / 797) - read 796))
  rw [← sound134 v, ← sound134 (v / 797), prefix135]

theorem step135 {a b total : ℕ} (lhs : q134 1865955979 = a) (rhs : q134 (1865955979 / 797) = b)
    (value : a - 797 * (b - 49281) = total) : q135 1865955979 = total := by
  simpa only [q135, if_neg (by decide : ¬ 1865955979 < 635209), lhs, rhs] using value

private theorem prefix136 : read 808 = 50078 := by fourth_kernel_rfl

theorem sound136 (v : ℕ) : q136 v = eval read l136 v := by
  change (if v < 654481 then read v else q135 v - 809 * (q135 (v / 809) - 50078)) =
    (if v < 654481 then read v else eval read l135 v - 809 * (eval read l135 (v / 809) - read 808))
  rw [← sound135 v, ← sound135 (v / 809), prefix136]

theorem step136 {a b total : ℕ} (lhs : q135 1865955979 = a) (rhs : q135 (1865955979 / 809) = b)
    (value : a - 809 * (b - 50078) = total) : q136 1865955979 = total := by
  simpa only [q136, if_neg (by decide : ¬ 1865955979 < 654481), lhs, rhs] using value

private theorem prefix137 : read 810 = 50887 := by fourth_kernel_rfl

theorem sound137 (v : ℕ) : q137 v = eval read l137 v := by
  change (if v < 657721 then read v else q136 v - 811 * (q136 (v / 811) - 50887)) =
    (if v < 657721 then read v else eval read l136 v - 811 * (eval read l136 (v / 811) - read 810))
  rw [← sound136 v, ← sound136 (v / 811), prefix137]

theorem step137 {a b total : ℕ} (lhs : q136 1865955979 = a) (rhs : q136 (1865955979 / 811) = b)
    (value : a - 811 * (b - 50887) = total) : q137 1865955979 = total := by
  simpa only [q137, if_neg (by decide : ¬ 1865955979 < 657721), lhs, rhs] using value

private theorem prefix138 : read 820 = 51698 := by fourth_kernel_rfl

theorem sound138 (v : ℕ) : q138 v = eval read l138 v := by
  change (if v < 674041 then read v else q137 v - 821 * (q137 (v / 821) - 51698)) =
    (if v < 674041 then read v else eval read l137 v - 821 * (eval read l137 (v / 821) - read 820))
  rw [← sound137 v, ← sound137 (v / 821), prefix138]

theorem step138 {a b total : ℕ} (lhs : q137 1865955979 = a) (rhs : q137 (1865955979 / 821) = b)
    (value : a - 821 * (b - 51698) = total) : q138 1865955979 = total := by
  simpa only [q138, if_neg (by decide : ¬ 1865955979 < 674041), lhs, rhs] using value

private theorem prefix139 : read 822 = 52519 := by fourth_kernel_rfl

theorem sound139 (v : ℕ) : q139 v = eval read l139 v := by
  change (if v < 677329 then read v else q138 v - 823 * (q138 (v / 823) - 52519)) =
    (if v < 677329 then read v else eval read l138 v - 823 * (eval read l138 (v / 823) - read 822))
  rw [← sound138 v, ← sound138 (v / 823), prefix139]

theorem step139 {a b total : ℕ} (lhs : q138 1865955979 = a) (rhs : q138 (1865955979 / 823) = b)
    (value : a - 823 * (b - 52519) = total) : q139 1865955979 = total := by
  simpa only [q139, if_neg (by decide : ¬ 1865955979 < 677329), lhs, rhs] using value

private theorem prefix140 : read 826 = 53342 := by fourth_kernel_rfl

theorem sound140 (v : ℕ) : q140 v = eval read l140 v := by
  change (if v < 683929 then read v else q139 v - 827 * (q139 (v / 827) - 53342)) =
    (if v < 683929 then read v else eval read l139 v - 827 * (eval read l139 (v / 827) - read 826))
  rw [← sound139 v, ← sound139 (v / 827), prefix140]

theorem step140 {a b total : ℕ} (lhs : q139 1865955979 = a) (rhs : q139 (1865955979 / 827) = b)
    (value : a - 827 * (b - 53342) = total) : q140 1865955979 = total := by
  simpa only [q140, if_neg (by decide : ¬ 1865955979 < 683929), lhs, rhs] using value

private theorem prefix141 : read 828 = 54169 := by fourth_kernel_rfl

theorem sound141 (v : ℕ) : q141 v = eval read l141 v := by
  change (if v < 687241 then read v else q140 v - 829 * (q140 (v / 829) - 54169)) =
    (if v < 687241 then read v else eval read l140 v - 829 * (eval read l140 (v / 829) - read 828))
  rw [← sound140 v, ← sound140 (v / 829), prefix141]

theorem step141 {a b total : ℕ} (lhs : q140 1865955979 = a) (rhs : q140 (1865955979 / 829) = b)
    (value : a - 829 * (b - 54169) = total) : q141 1865955979 = total := by
  simpa only [q141, if_neg (by decide : ¬ 1865955979 < 687241), lhs, rhs] using value

private theorem prefix142 : read 838 = 54998 := by fourth_kernel_rfl

theorem sound142 (v : ℕ) : q142 v = eval read l142 v := by
  change (if v < 703921 then read v else q141 v - 839 * (q141 (v / 839) - 54998)) =
    (if v < 703921 then read v else eval read l141 v - 839 * (eval read l141 (v / 839) - read 838))
  rw [← sound141 v, ← sound141 (v / 839), prefix142]

theorem step142 {a b total : ℕ} (lhs : q141 1865955979 = a) (rhs : q141 (1865955979 / 839) = b)
    (value : a - 839 * (b - 54998) = total) : q142 1865955979 = total := by
  simpa only [q142, if_neg (by decide : ¬ 1865955979 < 703921), lhs, rhs] using value

private theorem prefix143 : read 852 = 55837 := by fourth_kernel_rfl

theorem sound143 (v : ℕ) : q143 v = eval read l143 v := by
  change (if v < 727609 then read v else q142 v - 853 * (q142 (v / 853) - 55837)) =
    (if v < 727609 then read v else eval read l142 v - 853 * (eval read l142 (v / 853) - read 852))
  rw [← sound142 v, ← sound142 (v / 853), prefix143]

theorem step143 {a b total : ℕ} (lhs : q142 1865955979 = a) (rhs : q142 (1865955979 / 853) = b)
    (value : a - 853 * (b - 55837) = total) : q143 1865955979 = total := by
  simpa only [q143, if_neg (by decide : ¬ 1865955979 < 727609), lhs, rhs] using value

private theorem prefix144 : read 856 = 56690 := by fourth_kernel_rfl

theorem sound144 (v : ℕ) : q144 v = eval read l144 v := by
  change (if v < 734449 then read v else q143 v - 857 * (q143 (v / 857) - 56690)) =
    (if v < 734449 then read v else eval read l143 v - 857 * (eval read l143 (v / 857) - read 856))
  rw [← sound143 v, ← sound143 (v / 857), prefix144]

theorem step144 {a b total : ℕ} (lhs : q143 1865955979 = a) (rhs : q143 (1865955979 / 857) = b)
    (value : a - 857 * (b - 56690) = total) : q144 1865955979 = total := by
  simpa only [q144, if_neg (by decide : ¬ 1865955979 < 734449), lhs, rhs] using value

private theorem prefix145 : read 858 = 57547 := by fourth_kernel_rfl

theorem sound145 (v : ℕ) : q145 v = eval read l145 v := by
  change (if v < 737881 then read v else q144 v - 859 * (q144 (v / 859) - 57547)) =
    (if v < 737881 then read v else eval read l144 v - 859 * (eval read l144 (v / 859) - read 858))
  rw [← sound144 v, ← sound144 (v / 859), prefix145]

theorem step145 {a b total : ℕ} (lhs : q144 1865955979 = a) (rhs : q144 (1865955979 / 859) = b)
    (value : a - 859 * (b - 57547) = total) : q145 1865955979 = total := by
  simpa only [q145, if_neg (by decide : ¬ 1865955979 < 737881), lhs, rhs] using value

private theorem prefix146 : read 862 = 58406 := by fourth_kernel_rfl

theorem sound146 (v : ℕ) : q146 v = eval read l146 v := by
  change (if v < 744769 then read v else q145 v - 863 * (q145 (v / 863) - 58406)) =
    (if v < 744769 then read v else eval read l145 v - 863 * (eval read l145 (v / 863) - read 862))
  rw [← sound145 v, ← sound145 (v / 863), prefix146]

theorem step146 {a b total : ℕ} (lhs : q145 1865955979 = a) (rhs : q145 (1865955979 / 863) = b)
    (value : a - 863 * (b - 58406) = total) : q146 1865955979 = total := by
  simpa only [q146, if_neg (by decide : ¬ 1865955979 < 744769), lhs, rhs] using value

private theorem prefix147 : read 876 = 59269 := by fourth_kernel_rfl

theorem sound147 (v : ℕ) : q147 v = eval read l147 v := by
  change (if v < 769129 then read v else q146 v - 877 * (q146 (v / 877) - 59269)) =
    (if v < 769129 then read v else eval read l146 v - 877 * (eval read l146 (v / 877) - read 876))
  rw [← sound146 v, ← sound146 (v / 877), prefix147]

theorem step147 {a b total : ℕ} (lhs : q146 1865955979 = a) (rhs : q146 (1865955979 / 877) = b)
    (value : a - 877 * (b - 59269) = total) : q147 1865955979 = total := by
  simpa only [q147, if_neg (by decide : ¬ 1865955979 < 769129), lhs, rhs] using value

private theorem prefix148 : read 880 = 60146 := by fourth_kernel_rfl

theorem sound148 (v : ℕ) : q148 v = eval read l148 v := by
  change (if v < 776161 then read v else q147 v - 881 * (q147 (v / 881) - 60146)) =
    (if v < 776161 then read v else eval read l147 v - 881 * (eval read l147 (v / 881) - read 880))
  rw [← sound147 v, ← sound147 (v / 881), prefix148]

theorem step148 {a b total : ℕ} (lhs : q147 1865955979 = a) (rhs : q147 (1865955979 / 881) = b)
    (value : a - 881 * (b - 60146) = total) : q148 1865955979 = total := by
  simpa only [q148, if_neg (by decide : ¬ 1865955979 < 776161), lhs, rhs] using value

private theorem prefix149 : read 882 = 61027 := by fourth_kernel_rfl

theorem sound149 (v : ℕ) : q149 v = eval read l149 v := by
  change (if v < 779689 then read v else q148 v - 883 * (q148 (v / 883) - 61027)) =
    (if v < 779689 then read v else eval read l148 v - 883 * (eval read l148 (v / 883) - read 882))
  rw [← sound148 v, ← sound148 (v / 883), prefix149]

theorem step149 {a b total : ℕ} (lhs : q148 1865955979 = a) (rhs : q148 (1865955979 / 883) = b)
    (value : a - 883 * (b - 61027) = total) : q149 1865955979 = total := by
  simpa only [q149, if_neg (by decide : ¬ 1865955979 < 779689), lhs, rhs] using value

private theorem prefix150 : read 886 = 61910 := by fourth_kernel_rfl

theorem sound150 (v : ℕ) : q150 v = eval read l150 v := by
  change (if v < 786769 then read v else q149 v - 887 * (q149 (v / 887) - 61910)) =
    (if v < 786769 then read v else eval read l149 v - 887 * (eval read l149 (v / 887) - read 886))
  rw [← sound149 v, ← sound149 (v / 887), prefix150]

theorem step150 {a b total : ℕ} (lhs : q149 1865955979 = a) (rhs : q149 (1865955979 / 887) = b)
    (value : a - 887 * (b - 61910) = total) : q150 1865955979 = total := by
  simpa only [q150, if_neg (by decide : ¬ 1865955979 < 786769), lhs, rhs] using value

private theorem prefix151 : read 906 = 62797 := by fourth_kernel_rfl

theorem sound151 (v : ℕ) : q151 v = eval read l151 v := by
  change (if v < 822649 then read v else q150 v - 907 * (q150 (v / 907) - 62797)) =
    (if v < 822649 then read v else eval read l150 v - 907 * (eval read l150 (v / 907) - read 906))
  rw [← sound150 v, ← sound150 (v / 907), prefix151]

theorem step151 {a b total : ℕ} (lhs : q150 1865955979 = a) (rhs : q150 (1865955979 / 907) = b)
    (value : a - 907 * (b - 62797) = total) : q151 1865955979 = total := by
  simpa only [q151, if_neg (by decide : ¬ 1865955979 < 822649), lhs, rhs] using value

private theorem prefix152 : read 910 = 63704 := by fourth_kernel_rfl

theorem sound152 (v : ℕ) : q152 v = eval read l152 v := by
  change (if v < 829921 then read v else q151 v - 911 * (q151 (v / 911) - 63704)) =
    (if v < 829921 then read v else eval read l151 v - 911 * (eval read l151 (v / 911) - read 910))
  rw [← sound151 v, ← sound151 (v / 911), prefix152]

theorem step152 {a b total : ℕ} (lhs : q151 1865955979 = a) (rhs : q151 (1865955979 / 911) = b)
    (value : a - 911 * (b - 63704) = total) : q152 1865955979 = total := by
  simpa only [q152, if_neg (by decide : ¬ 1865955979 < 829921), lhs, rhs] using value

private theorem prefix153 : read 918 = 64615 := by fourth_kernel_rfl

theorem sound153 (v : ℕ) : q153 v = eval read l153 v := by
  change (if v < 844561 then read v else q152 v - 919 * (q152 (v / 919) - 64615)) =
    (if v < 844561 then read v else eval read l152 v - 919 * (eval read l152 (v / 919) - read 918))
  rw [← sound152 v, ← sound152 (v / 919), prefix153]

theorem step153 {a b total : ℕ} (lhs : q152 1865955979 = a) (rhs : q152 (1865955979 / 919) = b)
    (value : a - 919 * (b - 64615) = total) : q153 1865955979 = total := by
  simpa only [q153, if_neg (by decide : ¬ 1865955979 < 844561), lhs, rhs] using value

private theorem prefix154 : read 928 = 65534 := by fourth_kernel_rfl

theorem sound154 (v : ℕ) : q154 v = eval read l154 v := by
  change (if v < 863041 then read v else q153 v - 929 * (q153 (v / 929) - 65534)) =
    (if v < 863041 then read v else eval read l153 v - 929 * (eval read l153 (v / 929) - read 928))
  rw [← sound153 v, ← sound153 (v / 929), prefix154]

theorem step154 {a b total : ℕ} (lhs : q153 1865955979 = a) (rhs : q153 (1865955979 / 929) = b)
    (value : a - 929 * (b - 65534) = total) : q154 1865955979 = total := by
  simpa only [q154, if_neg (by decide : ¬ 1865955979 < 863041), lhs, rhs] using value

private theorem prefix155 : read 936 = 66463 := by fourth_kernel_rfl

theorem sound155 (v : ℕ) : q155 v = eval read l155 v := by
  change (if v < 877969 then read v else q154 v - 937 * (q154 (v / 937) - 66463)) =
    (if v < 877969 then read v else eval read l154 v - 937 * (eval read l154 (v / 937) - read 936))
  rw [← sound154 v, ← sound154 (v / 937), prefix155]

theorem step155 {a b total : ℕ} (lhs : q154 1865955979 = a) (rhs : q154 (1865955979 / 937) = b)
    (value : a - 937 * (b - 66463) = total) : q155 1865955979 = total := by
  simpa only [q155, if_neg (by decide : ¬ 1865955979 < 877969), lhs, rhs] using value

private theorem prefix156 : read 940 = 67400 := by fourth_kernel_rfl

theorem sound156 (v : ℕ) : q156 v = eval read l156 v := by
  change (if v < 885481 then read v else q155 v - 941 * (q155 (v / 941) - 67400)) =
    (if v < 885481 then read v else eval read l155 v - 941 * (eval read l155 (v / 941) - read 940))
  rw [← sound155 v, ← sound155 (v / 941), prefix156]

theorem step156 {a b total : ℕ} (lhs : q155 1865955979 = a) (rhs : q155 (1865955979 / 941) = b)
    (value : a - 941 * (b - 67400) = total) : q156 1865955979 = total := by
  simpa only [q156, if_neg (by decide : ¬ 1865955979 < 885481), lhs, rhs] using value

private theorem prefix157 : read 946 = 68341 := by fourth_kernel_rfl

theorem sound157 (v : ℕ) : q157 v = eval read l157 v := by
  change (if v < 896809 then read v else q156 v - 947 * (q156 (v / 947) - 68341)) =
    (if v < 896809 then read v else eval read l156 v - 947 * (eval read l156 (v / 947) - read 946))
  rw [← sound156 v, ← sound156 (v / 947), prefix157]

theorem step157 {a b total : ℕ} (lhs : q156 1865955979 = a) (rhs : q156 (1865955979 / 947) = b)
    (value : a - 947 * (b - 68341) = total) : q157 1865955979 = total := by
  simpa only [q157, if_neg (by decide : ¬ 1865955979 < 896809), lhs, rhs] using value

private theorem prefix158 : read 952 = 69288 := by fourth_kernel_rfl

theorem sound158 (v : ℕ) : q158 v = eval read l158 v := by
  change (if v < 908209 then read v else q157 v - 953 * (q157 (v / 953) - 69288)) =
    (if v < 908209 then read v else eval read l157 v - 953 * (eval read l157 (v / 953) - read 952))
  rw [← sound157 v, ← sound157 (v / 953), prefix158]

theorem step158 {a b total : ℕ} (lhs : q157 1865955979 = a) (rhs : q157 (1865955979 / 953) = b)
    (value : a - 953 * (b - 69288) = total) : q158 1865955979 = total := by
  simpa only [q158, if_neg (by decide : ¬ 1865955979 < 908209), lhs, rhs] using value

private theorem prefix159 : read 966 = 70241 := by fourth_kernel_rfl

theorem sound159 (v : ℕ) : q159 v = eval read l159 v := by
  change (if v < 935089 then read v else q158 v - 967 * (q158 (v / 967) - 70241)) =
    (if v < 935089 then read v else eval read l158 v - 967 * (eval read l158 (v / 967) - read 966))
  rw [← sound158 v, ← sound158 (v / 967), prefix159]

theorem step159 {a b total : ℕ} (lhs : q158 1865955979 = a) (rhs : q158 (1865955979 / 967) = b)
    (value : a - 967 * (b - 70241) = total) : q159 1865955979 = total := by
  simpa only [q159, if_neg (by decide : ¬ 1865955979 < 935089), lhs, rhs] using value

private theorem prefix160 : read 970 = 71208 := by fourth_kernel_rfl

theorem sound160 (v : ℕ) : q160 v = eval read l160 v := by
  change (if v < 942841 then read v else q159 v - 971 * (q159 (v / 971) - 71208)) =
    (if v < 942841 then read v else eval read l159 v - 971 * (eval read l159 (v / 971) - read 970))
  rw [← sound159 v, ← sound159 (v / 971), prefix160]

theorem step160 {a b total : ℕ} (lhs : q159 1865955979 = a) (rhs : q159 (1865955979 / 971) = b)
    (value : a - 971 * (b - 71208) = total) : q160 1865955979 = total := by
  simpa only [q160, if_neg (by decide : ¬ 1865955979 < 942841), lhs, rhs] using value

private theorem prefix161 : read 976 = 72179 := by fourth_kernel_rfl

theorem sound161 (v : ℕ) : q161 v = eval read l161 v := by
  change (if v < 954529 then read v else q160 v - 977 * (q160 (v / 977) - 72179)) =
    (if v < 954529 then read v else eval read l160 v - 977 * (eval read l160 (v / 977) - read 976))
  rw [← sound160 v, ← sound160 (v / 977), prefix161]

theorem step161 {a b total : ℕ} (lhs : q160 1865955979 = a) (rhs : q160 (1865955979 / 977) = b)
    (value : a - 977 * (b - 72179) = total) : q161 1865955979 = total := by
  simpa only [q161, if_neg (by decide : ¬ 1865955979 < 954529), lhs, rhs] using value

private theorem prefix162 : read 982 = 73156 := by fourth_kernel_rfl

theorem sound162 (v : ℕ) : q162 v = eval read l162 v := by
  change (if v < 966289 then read v else q161 v - 983 * (q161 (v / 983) - 73156)) =
    (if v < 966289 then read v else eval read l161 v - 983 * (eval read l161 (v / 983) - read 982))
  rw [← sound161 v, ← sound161 (v / 983), prefix162]

theorem step162 {a b total : ℕ} (lhs : q161 1865955979 = a) (rhs : q161 (1865955979 / 983) = b)
    (value : a - 983 * (b - 73156) = total) : q162 1865955979 = total := by
  simpa only [q162, if_neg (by decide : ¬ 1865955979 < 966289), lhs, rhs] using value

private theorem prefix163 : read 990 = 74139 := by fourth_kernel_rfl

theorem sound163 (v : ℕ) : q163 v = eval read l163 v := by
  change (if v < 982081 then read v else q162 v - 991 * (q162 (v / 991) - 74139)) =
    (if v < 982081 then read v else eval read l162 v - 991 * (eval read l162 (v / 991) - read 990))
  rw [← sound162 v, ← sound162 (v / 991), prefix163]

theorem step163 {a b total : ℕ} (lhs : q162 1865955979 = a) (rhs : q162 (1865955979 / 991) = b)
    (value : a - 991 * (b - 74139) = total) : q163 1865955979 = total := by
  simpa only [q163, if_neg (by decide : ¬ 1865955979 < 982081), lhs, rhs] using value

private theorem prefix164 : read 996 = 75130 := by fourth_kernel_rfl

theorem sound164 (v : ℕ) : q164 v = eval read l164 v := by
  change (if v < 994009 then read v else q163 v - 997 * (q163 (v / 997) - 75130)) =
    (if v < 994009 then read v else eval read l163 v - 997 * (eval read l163 (v / 997) - read 996))
  rw [← sound163 v, ← sound163 (v / 997), prefix164]

theorem step164 {a b total : ℕ} (lhs : q163 1865955979 = a) (rhs : q163 (1865955979 / 997) = b)
    (value : a - 997 * (b - 75130) = total) : q164 1865955979 = total := by
  simpa only [q164, if_neg (by decide : ¬ 1865955979 < 994009), lhs, rhs] using value

private theorem prefix165 : read 1008 = 76127 := by fourth_kernel_rfl

theorem sound165 (v : ℕ) : q165 v = eval read l165 v := by
  change (if v < 1018081 then read v else q164 v - 1009 * (q164 (v / 1009) - 76127)) =
    (if v < 1018081 then read v else eval read l164 v - 1009 * (eval read l164 (v / 1009) - read 1008))
  rw [← sound164 v, ← sound164 (v / 1009), prefix165]

theorem step165 {a b total : ℕ} (lhs : q164 1865955979 = a) (rhs : q164 (1865955979 / 1009) = b)
    (value : a - 1009 * (b - 76127) = total) : q165 1865955979 = total := by
  simpa only [q165, if_neg (by decide : ¬ 1865955979 < 1018081), lhs, rhs] using value

private theorem prefix166 : read 1012 = 77136 := by fourth_kernel_rfl

theorem sound166 (v : ℕ) : q166 v = eval read l166 v := by
  change (if v < 1026169 then read v else q165 v - 1013 * (q165 (v / 1013) - 77136)) =
    (if v < 1026169 then read v else eval read l165 v - 1013 * (eval read l165 (v / 1013) - read 1012))
  rw [← sound165 v, ← sound165 (v / 1013), prefix166]

theorem step166 {a b total : ℕ} (lhs : q165 1865955979 = a) (rhs : q165 (1865955979 / 1013) = b)
    (value : a - 1013 * (b - 77136) = total) : q166 1865955979 = total := by
  simpa only [q166, if_neg (by decide : ¬ 1865955979 < 1026169), lhs, rhs] using value

private theorem prefix167 : read 1018 = 78149 := by fourth_kernel_rfl

theorem sound167 (v : ℕ) : q167 v = eval read l167 v := by
  change (if v < 1038361 then read v else q166 v - 1019 * (q166 (v / 1019) - 78149)) =
    (if v < 1038361 then read v else eval read l166 v - 1019 * (eval read l166 (v / 1019) - read 1018))
  rw [← sound166 v, ← sound166 (v / 1019), prefix167]

theorem step167 {a b total : ℕ} (lhs : q166 1865955979 = a) (rhs : q166 (1865955979 / 1019) = b)
    (value : a - 1019 * (b - 78149) = total) : q167 1865955979 = total := by
  simpa only [q167, if_neg (by decide : ¬ 1865955979 < 1038361), lhs, rhs] using value

private theorem prefix168 : read 1020 = 79168 := by fourth_kernel_rfl

theorem sound168 (v : ℕ) : q168 v = eval read l168 v := by
  change (if v < 1042441 then read v else q167 v - 1021 * (q167 (v / 1021) - 79168)) =
    (if v < 1042441 then read v else eval read l167 v - 1021 * (eval read l167 (v / 1021) - read 1020))
  rw [← sound167 v, ← sound167 (v / 1021), prefix168]

theorem step168 {a b total : ℕ} (lhs : q167 1865955979 = a) (rhs : q167 (1865955979 / 1021) = b)
    (value : a - 1021 * (b - 79168) = total) : q168 1865955979 = total := by
  simpa only [q168, if_neg (by decide : ¬ 1865955979 < 1042441), lhs, rhs] using value

private theorem prefix169 : read 1030 = 80189 := by fourth_kernel_rfl

theorem sound169 (v : ℕ) : q169 v = eval read l169 v := by
  change (if v < 1062961 then read v else q168 v - 1031 * (q168 (v / 1031) - 80189)) =
    (if v < 1062961 then read v else eval read l168 v - 1031 * (eval read l168 (v / 1031) - read 1030))
  rw [← sound168 v, ← sound168 (v / 1031), prefix169]

theorem step169 {a b total : ℕ} (lhs : q168 1865955979 = a) (rhs : q168 (1865955979 / 1031) = b)
    (value : a - 1031 * (b - 80189) = total) : q169 1865955979 = total := by
  simpa only [q169, if_neg (by decide : ¬ 1865955979 < 1062961), lhs, rhs] using value

private theorem prefix170 : read 1032 = 81220 := by fourth_kernel_rfl

theorem sound170 (v : ℕ) : q170 v = eval read l170 v := by
  change (if v < 1067089 then read v else q169 v - 1033 * (q169 (v / 1033) - 81220)) =
    (if v < 1067089 then read v else eval read l169 v - 1033 * (eval read l169 (v / 1033) - read 1032))
  rw [← sound169 v, ← sound169 (v / 1033), prefix170]

theorem step170 {a b total : ℕ} (lhs : q169 1865955979 = a) (rhs : q169 (1865955979 / 1033) = b)
    (value : a - 1033 * (b - 81220) = total) : q170 1865955979 = total := by
  simpa only [q170, if_neg (by decide : ¬ 1865955979 < 1067089), lhs, rhs] using value

private theorem prefix171 : read 1038 = 82253 := by fourth_kernel_rfl

theorem sound171 (v : ℕ) : q171 v = eval read l171 v := by
  change (if v < 1079521 then read v else q170 v - 1039 * (q170 (v / 1039) - 82253)) =
    (if v < 1079521 then read v else eval read l170 v - 1039 * (eval read l170 (v / 1039) - read 1038))
  rw [← sound170 v, ← sound170 (v / 1039), prefix171]

theorem step171 {a b total : ℕ} (lhs : q170 1865955979 = a) (rhs : q170 (1865955979 / 1039) = b)
    (value : a - 1039 * (b - 82253) = total) : q171 1865955979 = total := by
  simpa only [q171, if_neg (by decide : ¬ 1865955979 < 1079521), lhs, rhs] using value

private theorem prefix172 : read 1048 = 83292 := by fourth_kernel_rfl

theorem sound172 (v : ℕ) : q172 v = eval read l172 v := by
  change (if v < 1100401 then read v else q171 v - 1049 * (q171 (v / 1049) - 83292)) =
    (if v < 1100401 then read v else eval read l171 v - 1049 * (eval read l171 (v / 1049) - read 1048))
  rw [← sound171 v, ← sound171 (v / 1049), prefix172]

theorem step172 {a b total : ℕ} (lhs : q171 1865955979 = a) (rhs : q171 (1865955979 / 1049) = b)
    (value : a - 1049 * (b - 83292) = total) : q172 1865955979 = total := by
  simpa only [q172, if_neg (by decide : ¬ 1865955979 < 1100401), lhs, rhs] using value

private theorem prefix173 : read 1050 = 84341 := by fourth_kernel_rfl

theorem sound173 (v : ℕ) : q173 v = eval read l173 v := by
  change (if v < 1104601 then read v else q172 v - 1051 * (q172 (v / 1051) - 84341)) =
    (if v < 1104601 then read v else eval read l172 v - 1051 * (eval read l172 (v / 1051) - read 1050))
  rw [← sound172 v, ← sound172 (v / 1051), prefix173]

theorem step173 {a b total : ℕ} (lhs : q172 1865955979 = a) (rhs : q172 (1865955979 / 1051) = b)
    (value : a - 1051 * (b - 84341) = total) : q173 1865955979 = total := by
  simpa only [q173, if_neg (by decide : ¬ 1865955979 < 1104601), lhs, rhs] using value

private theorem prefix174 : read 1060 = 85392 := by fourth_kernel_rfl

theorem sound174 (v : ℕ) : q174 v = eval read l174 v := by
  change (if v < 1125721 then read v else q173 v - 1061 * (q173 (v / 1061) - 85392)) =
    (if v < 1125721 then read v else eval read l173 v - 1061 * (eval read l173 (v / 1061) - read 1060))
  rw [← sound173 v, ← sound173 (v / 1061), prefix174]

theorem step174 {a b total : ℕ} (lhs : q173 1865955979 = a) (rhs : q173 (1865955979 / 1061) = b)
    (value : a - 1061 * (b - 85392) = total) : q174 1865955979 = total := by
  simpa only [q174, if_neg (by decide : ¬ 1865955979 < 1125721), lhs, rhs] using value

private theorem prefix175 : read 1062 = 86453 := by fourth_kernel_rfl

theorem sound175 (v : ℕ) : q175 v = eval read l175 v := by
  change (if v < 1129969 then read v else q174 v - 1063 * (q174 (v / 1063) - 86453)) =
    (if v < 1129969 then read v else eval read l174 v - 1063 * (eval read l174 (v / 1063) - read 1062))
  rw [← sound174 v, ← sound174 (v / 1063), prefix175]

theorem step175 {a b total : ℕ} (lhs : q174 1865955979 = a) (rhs : q174 (1865955979 / 1063) = b)
    (value : a - 1063 * (b - 86453) = total) : q175 1865955979 = total := by
  simpa only [q175, if_neg (by decide : ¬ 1865955979 < 1129969), lhs, rhs] using value

private theorem prefix176 : read 1068 = 87516 := by fourth_kernel_rfl

theorem sound176 (v : ℕ) : q176 v = eval read l176 v := by
  change (if v < 1142761 then read v else q175 v - 1069 * (q175 (v / 1069) - 87516)) =
    (if v < 1142761 then read v else eval read l175 v - 1069 * (eval read l175 (v / 1069) - read 1068))
  rw [← sound175 v, ← sound175 (v / 1069), prefix176]

theorem step176 {a b total : ℕ} (lhs : q175 1865955979 = a) (rhs : q175 (1865955979 / 1069) = b)
    (value : a - 1069 * (b - 87516) = total) : q176 1865955979 = total := by
  simpa only [q176, if_neg (by decide : ¬ 1865955979 < 1142761), lhs, rhs] using value

private theorem prefix177 : read 1086 = 88585 := by fourth_kernel_rfl

theorem sound177 (v : ℕ) : q177 v = eval read l177 v := by
  change (if v < 1181569 then read v else q176 v - 1087 * (q176 (v / 1087) - 88585)) =
    (if v < 1181569 then read v else eval read l176 v - 1087 * (eval read l176 (v / 1087) - read 1086))
  rw [← sound176 v, ← sound176 (v / 1087), prefix177]

theorem step177 {a b total : ℕ} (lhs : q176 1865955979 = a) (rhs : q176 (1865955979 / 1087) = b)
    (value : a - 1087 * (b - 88585) = total) : q177 1865955979 = total := by
  simpa only [q177, if_neg (by decide : ¬ 1865955979 < 1181569), lhs, rhs] using value

private theorem prefix178 : read 1090 = 89672 := by fourth_kernel_rfl

theorem sound178 (v : ℕ) : q178 v = eval read l178 v := by
  change (if v < 1190281 then read v else q177 v - 1091 * (q177 (v / 1091) - 89672)) =
    (if v < 1190281 then read v else eval read l177 v - 1091 * (eval read l177 (v / 1091) - read 1090))
  rw [← sound177 v, ← sound177 (v / 1091), prefix178]

theorem step178 {a b total : ℕ} (lhs : q177 1865955979 = a) (rhs : q177 (1865955979 / 1091) = b)
    (value : a - 1091 * (b - 89672) = total) : q178 1865955979 = total := by
  simpa only [q178, if_neg (by decide : ¬ 1865955979 < 1190281), lhs, rhs] using value

private theorem prefix179 : read 1092 = 90763 := by fourth_kernel_rfl

theorem sound179 (v : ℕ) : q179 v = eval read l179 v := by
  change (if v < 1194649 then read v else q178 v - 1093 * (q178 (v / 1093) - 90763)) =
    (if v < 1194649 then read v else eval read l178 v - 1093 * (eval read l178 (v / 1093) - read 1092))
  rw [← sound178 v, ← sound178 (v / 1093), prefix179]

theorem step179 {a b total : ℕ} (lhs : q178 1865955979 = a) (rhs : q178 (1865955979 / 1093) = b)
    (value : a - 1093 * (b - 90763) = total) : q179 1865955979 = total := by
  simpa only [q179, if_neg (by decide : ¬ 1865955979 < 1194649), lhs, rhs] using value

private theorem prefix180 : read 1096 = 91856 := by fourth_kernel_rfl

theorem sound180 (v : ℕ) : q180 v = eval read l180 v := by
  change (if v < 1203409 then read v else q179 v - 1097 * (q179 (v / 1097) - 91856)) =
    (if v < 1203409 then read v else eval read l179 v - 1097 * (eval read l179 (v / 1097) - read 1096))
  rw [← sound179 v, ← sound179 (v / 1097), prefix180]

theorem step180 {a b total : ℕ} (lhs : q179 1865955979 = a) (rhs : q179 (1865955979 / 1097) = b)
    (value : a - 1097 * (b - 91856) = total) : q180 1865955979 = total := by
  simpa only [q180, if_neg (by decide : ¬ 1865955979 < 1203409), lhs, rhs] using value

private theorem prefix181 : read 1102 = 92953 := by fourth_kernel_rfl

theorem sound181 (v : ℕ) : q181 v = eval read l181 v := by
  change (if v < 1216609 then read v else q180 v - 1103 * (q180 (v / 1103) - 92953)) =
    (if v < 1216609 then read v else eval read l180 v - 1103 * (eval read l180 (v / 1103) - read 1102))
  rw [← sound180 v, ← sound180 (v / 1103), prefix181]

theorem step181 {a b total : ℕ} (lhs : q180 1865955979 = a) (rhs : q180 (1865955979 / 1103) = b)
    (value : a - 1103 * (b - 92953) = total) : q181 1865955979 = total := by
  simpa only [q181, if_neg (by decide : ¬ 1865955979 < 1216609), lhs, rhs] using value

private theorem prefix182 : read 1108 = 94056 := by fourth_kernel_rfl

theorem sound182 (v : ℕ) : q182 v = eval read l182 v := by
  change (if v < 1229881 then read v else q181 v - 1109 * (q181 (v / 1109) - 94056)) =
    (if v < 1229881 then read v else eval read l181 v - 1109 * (eval read l181 (v / 1109) - read 1108))
  rw [← sound181 v, ← sound181 (v / 1109), prefix182]

theorem step182 {a b total : ℕ} (lhs : q181 1865955979 = a) (rhs : q181 (1865955979 / 1109) = b)
    (value : a - 1109 * (b - 94056) = total) : q182 1865955979 = total := by
  simpa only [q182, if_neg (by decide : ¬ 1865955979 < 1229881), lhs, rhs] using value

private theorem prefix183 : read 1116 = 95165 := by fourth_kernel_rfl

theorem sound183 (v : ℕ) : q183 v = eval read l183 v := by
  change (if v < 1247689 then read v else q182 v - 1117 * (q182 (v / 1117) - 95165)) =
    (if v < 1247689 then read v else eval read l182 v - 1117 * (eval read l182 (v / 1117) - read 1116))
  rw [← sound182 v, ← sound182 (v / 1117), prefix183]

theorem step183 {a b total : ℕ} (lhs : q182 1865955979 = a) (rhs : q182 (1865955979 / 1117) = b)
    (value : a - 1117 * (b - 95165) = total) : q183 1865955979 = total := by
  simpa only [q183, if_neg (by decide : ¬ 1865955979 < 1247689), lhs, rhs] using value

private theorem prefix184 : read 1122 = 96282 := by fourth_kernel_rfl

theorem sound184 (v : ℕ) : q184 v = eval read l184 v := by
  change (if v < 1261129 then read v else q183 v - 1123 * (q183 (v / 1123) - 96282)) =
    (if v < 1261129 then read v else eval read l183 v - 1123 * (eval read l183 (v / 1123) - read 1122))
  rw [← sound183 v, ← sound183 (v / 1123), prefix184]

theorem step184 {a b total : ℕ} (lhs : q183 1865955979 = a) (rhs : q183 (1865955979 / 1123) = b)
    (value : a - 1123 * (b - 96282) = total) : q184 1865955979 = total := by
  simpa only [q184, if_neg (by decide : ¬ 1865955979 < 1261129), lhs, rhs] using value

private theorem prefix185 : read 1128 = 97405 := by fourth_kernel_rfl

theorem sound185 (v : ℕ) : q185 v = eval read l185 v := by
  change (if v < 1274641 then read v else q184 v - 1129 * (q184 (v / 1129) - 97405)) =
    (if v < 1274641 then read v else eval read l184 v - 1129 * (eval read l184 (v / 1129) - read 1128))
  rw [← sound184 v, ← sound184 (v / 1129), prefix185]

theorem step185 {a b total : ℕ} (lhs : q184 1865955979 = a) (rhs : q184 (1865955979 / 1129) = b)
    (value : a - 1129 * (b - 97405) = total) : q185 1865955979 = total := by
  simpa only [q185, if_neg (by decide : ¬ 1865955979 < 1274641), lhs, rhs] using value

private theorem prefix186 : read 1150 = 98534 := by fourth_kernel_rfl

theorem sound186 (v : ℕ) : q186 v = eval read l186 v := by
  change (if v < 1324801 then read v else q185 v - 1151 * (q185 (v / 1151) - 98534)) =
    (if v < 1324801 then read v else eval read l185 v - 1151 * (eval read l185 (v / 1151) - read 1150))
  rw [← sound185 v, ← sound185 (v / 1151), prefix186]

theorem step186 {a b total : ℕ} (lhs : q185 1865955979 = a) (rhs : q185 (1865955979 / 1151) = b)
    (value : a - 1151 * (b - 98534) = total) : q186 1865955979 = total := by
  simpa only [q186, if_neg (by decide : ¬ 1865955979 < 1324801), lhs, rhs] using value

private theorem prefix187 : read 1152 = 99685 := by fourth_kernel_rfl

theorem sound187 (v : ℕ) : q187 v = eval read l187 v := by
  change (if v < 1329409 then read v else q186 v - 1153 * (q186 (v / 1153) - 99685)) =
    (if v < 1329409 then read v else eval read l186 v - 1153 * (eval read l186 (v / 1153) - read 1152))
  rw [← sound186 v, ← sound186 (v / 1153), prefix187]

theorem step187 {a b total : ℕ} (lhs : q186 1865955979 = a) (rhs : q186 (1865955979 / 1153) = b)
    (value : a - 1153 * (b - 99685) = total) : q187 1865955979 = total := by
  simpa only [q187, if_neg (by decide : ¬ 1865955979 < 1329409), lhs, rhs] using value

private theorem prefix188 : read 1162 = 100838 := by fourth_kernel_rfl

theorem sound188 (v : ℕ) : q188 v = eval read l188 v := by
  change (if v < 1352569 then read v else q187 v - 1163 * (q187 (v / 1163) - 100838)) =
    (if v < 1352569 then read v else eval read l187 v - 1163 * (eval read l187 (v / 1163) - read 1162))
  rw [← sound187 v, ← sound187 (v / 1163), prefix188]

theorem step188 {a b total : ℕ} (lhs : q187 1865955979 = a) (rhs : q187 (1865955979 / 1163) = b)
    (value : a - 1163 * (b - 100838) = total) : q188 1865955979 = total := by
  simpa only [q188, if_neg (by decide : ¬ 1865955979 < 1352569), lhs, rhs] using value

private theorem prefix189 : read 1170 = 102001 := by fourth_kernel_rfl

theorem sound189 (v : ℕ) : q189 v = eval read l189 v := by
  change (if v < 1371241 then read v else q188 v - 1171 * (q188 (v / 1171) - 102001)) =
    (if v < 1371241 then read v else eval read l188 v - 1171 * (eval read l188 (v / 1171) - read 1170))
  rw [← sound188 v, ← sound188 (v / 1171), prefix189]

theorem step189 {a b total : ℕ} (lhs : q188 1865955979 = a) (rhs : q188 (1865955979 / 1171) = b)
    (value : a - 1171 * (b - 102001) = total) : q189 1865955979 = total := by
  simpa only [q189, if_neg (by decide : ¬ 1865955979 < 1371241), lhs, rhs] using value

private theorem prefix190 : read 1180 = 103172 := by fourth_kernel_rfl

theorem sound190 (v : ℕ) : q190 v = eval read l190 v := by
  change (if v < 1394761 then read v else q189 v - 1181 * (q189 (v / 1181) - 103172)) =
    (if v < 1394761 then read v else eval read l189 v - 1181 * (eval read l189 (v / 1181) - read 1180))
  rw [← sound189 v, ← sound189 (v / 1181), prefix190]

theorem step190 {a b total : ℕ} (lhs : q189 1865955979 = a) (rhs : q189 (1865955979 / 1181) = b)
    (value : a - 1181 * (b - 103172) = total) : q190 1865955979 = total := by
  simpa only [q190, if_neg (by decide : ¬ 1865955979 < 1394761), lhs, rhs] using value

private theorem prefix191 : read 1186 = 104353 := by fourth_kernel_rfl

theorem sound191 (v : ℕ) : q191 v = eval read l191 v := by
  change (if v < 1408969 then read v else q190 v - 1187 * (q190 (v / 1187) - 104353)) =
    (if v < 1408969 then read v else eval read l190 v - 1187 * (eval read l190 (v / 1187) - read 1186))
  rw [← sound190 v, ← sound190 (v / 1187), prefix191]

theorem step191 {a b total : ℕ} (lhs : q190 1865955979 = a) (rhs : q190 (1865955979 / 1187) = b)
    (value : a - 1187 * (b - 104353) = total) : q191 1865955979 = total := by
  simpa only [q191, if_neg (by decide : ¬ 1865955979 < 1408969), lhs, rhs] using value

private theorem prefix192 : read 1192 = 105540 := by fourth_kernel_rfl

theorem sound192 (v : ℕ) : q192 v = eval read l192 v := by
  change (if v < 1423249 then read v else q191 v - 1193 * (q191 (v / 1193) - 105540)) =
    (if v < 1423249 then read v else eval read l191 v - 1193 * (eval read l191 (v / 1193) - read 1192))
  rw [← sound191 v, ← sound191 (v / 1193), prefix192]

theorem step192 {a b total : ℕ} (lhs : q191 1865955979 = a) (rhs : q191 (1865955979 / 1193) = b)
    (value : a - 1193 * (b - 105540) = total) : q192 1865955979 = total := by
  simpa only [q192, if_neg (by decide : ¬ 1865955979 < 1423249), lhs, rhs] using value

private theorem prefix193 : read 1200 = 106733 := by fourth_kernel_rfl

theorem sound193 (v : ℕ) : q193 v = eval read l193 v := by
  change (if v < 1442401 then read v else q192 v - 1201 * (q192 (v / 1201) - 106733)) =
    (if v < 1442401 then read v else eval read l192 v - 1201 * (eval read l192 (v / 1201) - read 1200))
  rw [← sound192 v, ← sound192 (v / 1201), prefix193]

theorem step193 {a b total : ℕ} (lhs : q192 1865955979 = a) (rhs : q192 (1865955979 / 1201) = b)
    (value : a - 1201 * (b - 106733) = total) : q193 1865955979 = total := by
  simpa only [q193, if_neg (by decide : ¬ 1865955979 < 1442401), lhs, rhs] using value

private theorem prefix194 : read 1212 = 107934 := by fourth_kernel_rfl

theorem sound194 (v : ℕ) : q194 v = eval read l194 v := by
  change (if v < 1471369 then read v else q193 v - 1213 * (q193 (v / 1213) - 107934)) =
    (if v < 1471369 then read v else eval read l193 v - 1213 * (eval read l193 (v / 1213) - read 1212))
  rw [← sound193 v, ← sound193 (v / 1213), prefix194]

theorem step194 {a b total : ℕ} (lhs : q193 1865955979 = a) (rhs : q193 (1865955979 / 1213) = b)
    (value : a - 1213 * (b - 107934) = total) : q194 1865955979 = total := by
  simpa only [q194, if_neg (by decide : ¬ 1865955979 < 1471369), lhs, rhs] using value

private theorem prefix195 : read 1216 = 109147 := by fourth_kernel_rfl

theorem sound195 (v : ℕ) : q195 v = eval read l195 v := by
  change (if v < 1481089 then read v else q194 v - 1217 * (q194 (v / 1217) - 109147)) =
    (if v < 1481089 then read v else eval read l194 v - 1217 * (eval read l194 (v / 1217) - read 1216))
  rw [← sound194 v, ← sound194 (v / 1217), prefix195]

theorem step195 {a b total : ℕ} (lhs : q194 1865955979 = a) (rhs : q194 (1865955979 / 1217) = b)
    (value : a - 1217 * (b - 109147) = total) : q195 1865955979 = total := by
  simpa only [q195, if_neg (by decide : ¬ 1865955979 < 1481089), lhs, rhs] using value

private theorem prefix196 : read 1222 = 110364 := by fourth_kernel_rfl

theorem sound196 (v : ℕ) : q196 v = eval read l196 v := by
  change (if v < 1495729 then read v else q195 v - 1223 * (q195 (v / 1223) - 110364)) =
    (if v < 1495729 then read v else eval read l195 v - 1223 * (eval read l195 (v / 1223) - read 1222))
  rw [← sound195 v, ← sound195 (v / 1223), prefix196]

theorem step196 {a b total : ℕ} (lhs : q195 1865955979 = a) (rhs : q195 (1865955979 / 1223) = b)
    (value : a - 1223 * (b - 110364) = total) : q196 1865955979 = total := by
  simpa only [q196, if_neg (by decide : ¬ 1865955979 < 1495729), lhs, rhs] using value

private theorem prefix197 : read 1228 = 111587 := by fourth_kernel_rfl

theorem sound197 (v : ℕ) : q197 v = eval read l197 v := by
  change (if v < 1510441 then read v else q196 v - 1229 * (q196 (v / 1229) - 111587)) =
    (if v < 1510441 then read v else eval read l196 v - 1229 * (eval read l196 (v / 1229) - read 1228))
  rw [← sound196 v, ← sound196 (v / 1229), prefix197]

theorem step197 {a b total : ℕ} (lhs : q196 1865955979 = a) (rhs : q196 (1865955979 / 1229) = b)
    (value : a - 1229 * (b - 111587) = total) : q197 1865955979 = total := by
  simpa only [q197, if_neg (by decide : ¬ 1865955979 < 1510441), lhs, rhs] using value

private theorem prefix198 : read 1230 = 112816 := by fourth_kernel_rfl

theorem sound198 (v : ℕ) : q198 v = eval read l198 v := by
  change (if v < 1515361 then read v else q197 v - 1231 * (q197 (v / 1231) - 112816)) =
    (if v < 1515361 then read v else eval read l197 v - 1231 * (eval read l197 (v / 1231) - read 1230))
  rw [← sound197 v, ← sound197 (v / 1231), prefix198]

theorem step198 {a b total : ℕ} (lhs : q197 1865955979 = a) (rhs : q197 (1865955979 / 1231) = b)
    (value : a - 1231 * (b - 112816) = total) : q198 1865955979 = total := by
  simpa only [q198, if_neg (by decide : ¬ 1865955979 < 1515361), lhs, rhs] using value

#print axioms sound198

end OMA.S_mo_212985.FifthRough
