import QuartoNiveisDiretos

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace OMA.S_mo_212985.FourthSpecialized

theorem link1 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 121 ≤ v)
    (left : q0 base v = a) (right : q0 base (v/11) = b)
    (arith : a - 11 * (b - 17) = z) : q1 base v = z := by
  simpa only [q1, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link2 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 169 ≤ v)
    (left : q1 base v = a) (right : q1 base (v/13) = b)
    (arith : a - 13 * (b - 28) = z) : q2 base v = z := by
  simpa only [q2, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link3 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 289 ≤ v)
    (left : q2 base v = a) (right : q2 base (v/17) = b)
    (arith : a - 17 * (b - 41) = z) : q3 base v = z := by
  simpa only [q3, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link4 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 361 ≤ v)
    (left : q3 base v = a) (right : q3 base (v/19) = b)
    (arith : a - 19 * (b - 58) = z) : q4 base v = z := by
  simpa only [q4, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link5 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 529 ≤ v)
    (left : q4 base v = a) (right : q4 base (v/23) = b)
    (arith : a - 23 * (b - 77) = z) : q5 base v = z := by
  simpa only [q5, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link6 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 841 ≤ v)
    (left : q5 base v = a) (right : q5 base (v/29) = b)
    (arith : a - 29 * (b - 100) = z) : q6 base v = z := by
  simpa only [q6, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link7 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 961 ≤ v)
    (left : q6 base v = a) (right : q6 base (v/31) = b)
    (arith : a - 31 * (b - 129) = z) : q7 base v = z := by
  simpa only [q7, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link8 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 1369 ≤ v)
    (left : q7 base v = a) (right : q7 base (v/37) = b)
    (arith : a - 37 * (b - 160) = z) : q8 base v = z := by
  simpa only [q8, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link9 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 1681 ≤ v)
    (left : q8 base v = a) (right : q8 base (v/41) = b)
    (arith : a - 41 * (b - 197) = z) : q9 base v = z := by
  simpa only [q9, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link10 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 1849 ≤ v)
    (left : q9 base v = a) (right : q9 base (v/43) = b)
    (arith : a - 43 * (b - 238) = z) : q10 base v = z := by
  simpa only [q10, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link11 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 2209 ≤ v)
    (left : q10 base v = a) (right : q10 base (v/47) = b)
    (arith : a - 47 * (b - 281) = z) : q11 base v = z := by
  simpa only [q11, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link12 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 2809 ≤ v)
    (left : q11 base v = a) (right : q11 base (v/53) = b)
    (arith : a - 53 * (b - 328) = z) : q12 base v = z := by
  simpa only [q12, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link13 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 3481 ≤ v)
    (left : q12 base v = a) (right : q12 base (v/59) = b)
    (arith : a - 59 * (b - 381) = z) : q13 base v = z := by
  simpa only [q13, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link14 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 3721 ≤ v)
    (left : q13 base v = a) (right : q13 base (v/61) = b)
    (arith : a - 61 * (b - 440) = z) : q14 base v = z := by
  simpa only [q14, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link15 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 4489 ≤ v)
    (left : q14 base v = a) (right : q14 base (v/67) = b)
    (arith : a - 67 * (b - 501) = z) : q15 base v = z := by
  simpa only [q15, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link16 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 5041 ≤ v)
    (left : q15 base v = a) (right : q15 base (v/71) = b)
    (arith : a - 71 * (b - 568) = z) : q16 base v = z := by
  simpa only [q16, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link17 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 5329 ≤ v)
    (left : q16 base v = a) (right : q16 base (v/73) = b)
    (arith : a - 73 * (b - 639) = z) : q17 base v = z := by
  simpa only [q17, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link18 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 6241 ≤ v)
    (left : q17 base v = a) (right : q17 base (v/79) = b)
    (arith : a - 79 * (b - 712) = z) : q18 base v = z := by
  simpa only [q18, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link19 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 6889 ≤ v)
    (left : q18 base v = a) (right : q18 base (v/83) = b)
    (arith : a - 83 * (b - 791) = z) : q19 base v = z := by
  simpa only [q19, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link20 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 7921 ≤ v)
    (left : q19 base v = a) (right : q19 base (v/89) = b)
    (arith : a - 89 * (b - 874) = z) : q20 base v = z := by
  simpa only [q20, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link21 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 9409 ≤ v)
    (left : q20 base v = a) (right : q20 base (v/97) = b)
    (arith : a - 97 * (b - 963) = z) : q21 base v = z := by
  simpa only [q21, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link22 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 10201 ≤ v)
    (left : q21 base v = a) (right : q21 base (v/101) = b)
    (arith : a - 101 * (b - 1060) = z) : q22 base v = z := by
  simpa only [q22, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link23 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 10609 ≤ v)
    (left : q22 base v = a) (right : q22 base (v/103) = b)
    (arith : a - 103 * (b - 1161) = z) : q23 base v = z := by
  simpa only [q23, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link24 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 11449 ≤ v)
    (left : q23 base v = a) (right : q23 base (v/107) = b)
    (arith : a - 107 * (b - 1264) = z) : q24 base v = z := by
  simpa only [q24, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link25 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 11881 ≤ v)
    (left : q24 base v = a) (right : q24 base (v/109) = b)
    (arith : a - 109 * (b - 1371) = z) : q25 base v = z := by
  simpa only [q25, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link26 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 12769 ≤ v)
    (left : q25 base v = a) (right : q25 base (v/113) = b)
    (arith : a - 113 * (b - 1480) = z) : q26 base v = z := by
  simpa only [q26, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link27 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 16129 ≤ v)
    (left : q26 base v = a) (right : q26 base (v/127) = b)
    (arith : a - 127 * (b - 1593) = z) : q27 base v = z := by
  simpa only [q27, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link28 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 17161 ≤ v)
    (left : q27 base v = a) (right : q27 base (v/131) = b)
    (arith : a - 131 * (b - 1720) = z) : q28 base v = z := by
  simpa only [q28, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link29 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 18769 ≤ v)
    (left : q28 base v = a) (right : q28 base (v/137) = b)
    (arith : a - 137 * (b - 1851) = z) : q29 base v = z := by
  simpa only [q29, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link30 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 19321 ≤ v)
    (left : q29 base v = a) (right : q29 base (v/139) = b)
    (arith : a - 139 * (b - 1988) = z) : q30 base v = z := by
  simpa only [q30, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link31 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 22201 ≤ v)
    (left : q30 base v = a) (right : q30 base (v/149) = b)
    (arith : a - 149 * (b - 2127) = z) : q31 base v = z := by
  simpa only [q31, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link32 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 22801 ≤ v)
    (left : q31 base v = a) (right : q31 base (v/151) = b)
    (arith : a - 151 * (b - 2276) = z) : q32 base v = z := by
  simpa only [q32, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link33 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 24649 ≤ v)
    (left : q32 base v = a) (right : q32 base (v/157) = b)
    (arith : a - 157 * (b - 2427) = z) : q33 base v = z := by
  simpa only [q33, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link34 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 26569 ≤ v)
    (left : q33 base v = a) (right : q33 base (v/163) = b)
    (arith : a - 163 * (b - 2584) = z) : q34 base v = z := by
  simpa only [q34, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link35 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 27889 ≤ v)
    (left : q34 base v = a) (right : q34 base (v/167) = b)
    (arith : a - 167 * (b - 2747) = z) : q35 base v = z := by
  simpa only [q35, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link36 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 29929 ≤ v)
    (left : q35 base v = a) (right : q35 base (v/173) = b)
    (arith : a - 173 * (b - 2914) = z) : q36 base v = z := by
  simpa only [q36, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link37 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 32041 ≤ v)
    (left : q36 base v = a) (right : q36 base (v/179) = b)
    (arith : a - 179 * (b - 3087) = z) : q37 base v = z := by
  simpa only [q37, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link38 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 32761 ≤ v)
    (left : q37 base v = a) (right : q37 base (v/181) = b)
    (arith : a - 181 * (b - 3266) = z) : q38 base v = z := by
  simpa only [q38, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link39 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 36481 ≤ v)
    (left : q38 base v = a) (right : q38 base (v/191) = b)
    (arith : a - 191 * (b - 3447) = z) : q39 base v = z := by
  simpa only [q39, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link40 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 37249 ≤ v)
    (left : q39 base v = a) (right : q39 base (v/193) = b)
    (arith : a - 193 * (b - 3638) = z) : q40 base v = z := by
  simpa only [q40, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link41 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 38809 ≤ v)
    (left : q40 base v = a) (right : q40 base (v/197) = b)
    (arith : a - 197 * (b - 3831) = z) : q41 base v = z := by
  simpa only [q41, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link42 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 39601 ≤ v)
    (left : q41 base v = a) (right : q41 base (v/199) = b)
    (arith : a - 199 * (b - 4028) = z) : q42 base v = z := by
  simpa only [q42, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link43 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 44521 ≤ v)
    (left : q42 base v = a) (right : q42 base (v/211) = b)
    (arith : a - 211 * (b - 4227) = z) : q43 base v = z := by
  simpa only [q43, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link44 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 49729 ≤ v)
    (left : q43 base v = a) (right : q43 base (v/223) = b)
    (arith : a - 223 * (b - 4438) = z) : q44 base v = z := by
  simpa only [q44, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link45 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 51529 ≤ v)
    (left : q44 base v = a) (right : q44 base (v/227) = b)
    (arith : a - 227 * (b - 4661) = z) : q45 base v = z := by
  simpa only [q45, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link46 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 52441 ≤ v)
    (left : q45 base v = a) (right : q45 base (v/229) = b)
    (arith : a - 229 * (b - 4888) = z) : q46 base v = z := by
  simpa only [q46, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link47 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 54289 ≤ v)
    (left : q46 base v = a) (right : q46 base (v/233) = b)
    (arith : a - 233 * (b - 5117) = z) : q47 base v = z := by
  simpa only [q47, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link48 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 57121 ≤ v)
    (left : q47 base v = a) (right : q47 base (v/239) = b)
    (arith : a - 239 * (b - 5350) = z) : q48 base v = z := by
  simpa only [q48, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link49 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 58081 ≤ v)
    (left : q48 base v = a) (right : q48 base (v/241) = b)
    (arith : a - 241 * (b - 5589) = z) : q49 base v = z := by
  simpa only [q49, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link50 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 63001 ≤ v)
    (left : q49 base v = a) (right : q49 base (v/251) = b)
    (arith : a - 251 * (b - 5830) = z) : q50 base v = z := by
  simpa only [q50, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link51 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 66049 ≤ v)
    (left : q50 base v = a) (right : q50 base (v/257) = b)
    (arith : a - 257 * (b - 6081) = z) : q51 base v = z := by
  simpa only [q51, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link52 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 69169 ≤ v)
    (left : q51 base v = a) (right : q51 base (v/263) = b)
    (arith : a - 263 * (b - 6338) = z) : q52 base v = z := by
  simpa only [q52, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link53 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 72361 ≤ v)
    (left : q52 base v = a) (right : q52 base (v/269) = b)
    (arith : a - 269 * (b - 6601) = z) : q53 base v = z := by
  simpa only [q53, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link54 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 73441 ≤ v)
    (left : q53 base v = a) (right : q53 base (v/271) = b)
    (arith : a - 271 * (b - 6870) = z) : q54 base v = z := by
  simpa only [q54, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link55 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 76729 ≤ v)
    (left : q54 base v = a) (right : q54 base (v/277) = b)
    (arith : a - 277 * (b - 7141) = z) : q55 base v = z := by
  simpa only [q55, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link56 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 78961 ≤ v)
    (left : q55 base v = a) (right : q55 base (v/281) = b)
    (arith : a - 281 * (b - 7418) = z) : q56 base v = z := by
  simpa only [q56, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link57 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 80089 ≤ v)
    (left : q56 base v = a) (right : q56 base (v/283) = b)
    (arith : a - 283 * (b - 7699) = z) : q57 base v = z := by
  simpa only [q57, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link58 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 85849 ≤ v)
    (left : q57 base v = a) (right : q57 base (v/293) = b)
    (arith : a - 293 * (b - 7982) = z) : q58 base v = z := by
  simpa only [q58, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link59 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 94249 ≤ v)
    (left : q58 base v = a) (right : q58 base (v/307) = b)
    (arith : a - 307 * (b - 8275) = z) : q59 base v = z := by
  simpa only [q59, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link60 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 96721 ≤ v)
    (left : q59 base v = a) (right : q59 base (v/311) = b)
    (arith : a - 311 * (b - 8582) = z) : q60 base v = z := by
  simpa only [q60, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link61 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 97969 ≤ v)
    (left : q60 base v = a) (right : q60 base (v/313) = b)
    (arith : a - 313 * (b - 8893) = z) : q61 base v = z := by
  simpa only [q61, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link62 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 100489 ≤ v)
    (left : q61 base v = a) (right : q61 base (v/317) = b)
    (arith : a - 317 * (b - 9206) = z) : q62 base v = z := by
  simpa only [q62, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link63 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 109561 ≤ v)
    (left : q62 base v = a) (right : q62 base (v/331) = b)
    (arith : a - 331 * (b - 9523) = z) : q63 base v = z := by
  simpa only [q63, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link64 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 113569 ≤ v)
    (left : q63 base v = a) (right : q63 base (v/337) = b)
    (arith : a - 337 * (b - 9854) = z) : q64 base v = z := by
  simpa only [q64, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link65 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 120409 ≤ v)
    (left : q64 base v = a) (right : q64 base (v/347) = b)
    (arith : a - 347 * (b - 10191) = z) : q65 base v = z := by
  simpa only [q65, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link66 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 121801 ≤ v)
    (left : q65 base v = a) (right : q65 base (v/349) = b)
    (arith : a - 349 * (b - 10538) = z) : q66 base v = z := by
  simpa only [q66, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link67 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 124609 ≤ v)
    (left : q66 base v = a) (right : q66 base (v/353) = b)
    (arith : a - 353 * (b - 10887) = z) : q67 base v = z := by
  simpa only [q67, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link68 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 128881 ≤ v)
    (left : q67 base v = a) (right : q67 base (v/359) = b)
    (arith : a - 359 * (b - 11240) = z) : q68 base v = z := by
  simpa only [q68, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link69 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 134689 ≤ v)
    (left : q68 base v = a) (right : q68 base (v/367) = b)
    (arith : a - 367 * (b - 11599) = z) : q69 base v = z := by
  simpa only [q69, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link70 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 139129 ≤ v)
    (left : q69 base v = a) (right : q69 base (v/373) = b)
    (arith : a - 373 * (b - 11966) = z) : q70 base v = z := by
  simpa only [q70, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link71 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 143641 ≤ v)
    (left : q70 base v = a) (right : q70 base (v/379) = b)
    (arith : a - 379 * (b - 12339) = z) : q71 base v = z := by
  simpa only [q71, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link72 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 146689 ≤ v)
    (left : q71 base v = a) (right : q71 base (v/383) = b)
    (arith : a - 383 * (b - 12718) = z) : q72 base v = z := by
  simpa only [q72, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link73 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 151321 ≤ v)
    (left : q72 base v = a) (right : q72 base (v/389) = b)
    (arith : a - 389 * (b - 13101) = z) : q73 base v = z := by
  simpa only [q73, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link74 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 157609 ≤ v)
    (left : q73 base v = a) (right : q73 base (v/397) = b)
    (arith : a - 397 * (b - 13490) = z) : q74 base v = z := by
  simpa only [q74, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link75 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 160801 ≤ v)
    (left : q74 base v = a) (right : q74 base (v/401) = b)
    (arith : a - 401 * (b - 13887) = z) : q75 base v = z := by
  simpa only [q75, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link76 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 167281 ≤ v)
    (left : q75 base v = a) (right : q75 base (v/409) = b)
    (arith : a - 409 * (b - 14288) = z) : q76 base v = z := by
  simpa only [q76, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link77 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 175561 ≤ v)
    (left : q76 base v = a) (right : q76 base (v/419) = b)
    (arith : a - 419 * (b - 14697) = z) : q77 base v = z := by
  simpa only [q77, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link78 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 177241 ≤ v)
    (left : q77 base v = a) (right : q77 base (v/421) = b)
    (arith : a - 421 * (b - 15116) = z) : q78 base v = z := by
  simpa only [q78, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link79 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 185761 ≤ v)
    (left : q78 base v = a) (right : q78 base (v/431) = b)
    (arith : a - 431 * (b - 15537) = z) : q79 base v = z := by
  simpa only [q79, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link80 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 187489 ≤ v)
    (left : q79 base v = a) (right : q79 base (v/433) = b)
    (arith : a - 433 * (b - 15968) = z) : q80 base v = z := by
  simpa only [q80, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link81 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 192721 ≤ v)
    (left : q80 base v = a) (right : q80 base (v/439) = b)
    (arith : a - 439 * (b - 16401) = z) : q81 base v = z := by
  simpa only [q81, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link82 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 196249 ≤ v)
    (left : q81 base v = a) (right : q81 base (v/443) = b)
    (arith : a - 443 * (b - 16840) = z) : q82 base v = z := by
  simpa only [q82, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link83 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 201601 ≤ v)
    (left : q82 base v = a) (right : q82 base (v/449) = b)
    (arith : a - 449 * (b - 17283) = z) : q83 base v = z := by
  simpa only [q83, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link84 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 208849 ≤ v)
    (left : q83 base v = a) (right : q83 base (v/457) = b)
    (arith : a - 457 * (b - 17732) = z) : q84 base v = z := by
  simpa only [q84, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link85 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 212521 ≤ v)
    (left : q84 base v = a) (right : q84 base (v/461) = b)
    (arith : a - 461 * (b - 18189) = z) : q85 base v = z := by
  simpa only [q85, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link86 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 214369 ≤ v)
    (left : q85 base v = a) (right : q85 base (v/463) = b)
    (arith : a - 463 * (b - 18650) = z) : q86 base v = z := by
  simpa only [q86, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link87 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 218089 ≤ v)
    (left : q86 base v = a) (right : q86 base (v/467) = b)
    (arith : a - 467 * (b - 19113) = z) : q87 base v = z := by
  simpa only [q87, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link88 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 229441 ≤ v)
    (left : q87 base v = a) (right : q87 base (v/479) = b)
    (arith : a - 479 * (b - 19580) = z) : q88 base v = z := by
  simpa only [q88, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link89 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 237169 ≤ v)
    (left : q88 base v = a) (right : q88 base (v/487) = b)
    (arith : a - 487 * (b - 20059) = z) : q89 base v = z := by
  simpa only [q89, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link90 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 241081 ≤ v)
    (left : q89 base v = a) (right : q89 base (v/491) = b)
    (arith : a - 491 * (b - 20546) = z) : q90 base v = z := by
  simpa only [q90, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link91 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 249001 ≤ v)
    (left : q90 base v = a) (right : q90 base (v/499) = b)
    (arith : a - 499 * (b - 21037) = z) : q91 base v = z := by
  simpa only [q91, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link92 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 253009 ≤ v)
    (left : q91 base v = a) (right : q91 base (v/503) = b)
    (arith : a - 503 * (b - 21536) = z) : q92 base v = z := by
  simpa only [q92, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link93 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 259081 ≤ v)
    (left : q92 base v = a) (right : q92 base (v/509) = b)
    (arith : a - 509 * (b - 22039) = z) : q93 base v = z := by
  simpa only [q93, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link94 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 271441 ≤ v)
    (left : q93 base v = a) (right : q93 base (v/521) = b)
    (arith : a - 521 * (b - 22548) = z) : q94 base v = z := by
  simpa only [q94, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link95 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 273529 ≤ v)
    (left : q94 base v = a) (right : q94 base (v/523) = b)
    (arith : a - 523 * (b - 23069) = z) : q95 base v = z := by
  simpa only [q95, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link96 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 292681 ≤ v)
    (left : q95 base v = a) (right : q95 base (v/541) = b)
    (arith : a - 541 * (b - 23592) = z) : q96 base v = z := by
  simpa only [q96, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link97 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 299209 ≤ v)
    (left : q96 base v = a) (right : q96 base (v/547) = b)
    (arith : a - 547 * (b - 24133) = z) : q97 base v = z := by
  simpa only [q97, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link98 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 310249 ≤ v)
    (left : q97 base v = a) (right : q97 base (v/557) = b)
    (arith : a - 557 * (b - 24680) = z) : q98 base v = z := by
  simpa only [q98, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link99 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 316969 ≤ v)
    (left : q98 base v = a) (right : q98 base (v/563) = b)
    (arith : a - 563 * (b - 25237) = z) : q99 base v = z := by
  simpa only [q99, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link100 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 323761 ≤ v)
    (left : q99 base v = a) (right : q99 base (v/569) = b)
    (arith : a - 569 * (b - 25800) = z) : q100 base v = z := by
  simpa only [q100, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link101 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 326041 ≤ v)
    (left : q100 base v = a) (right : q100 base (v/571) = b)
    (arith : a - 571 * (b - 26369) = z) : q101 base v = z := by
  simpa only [q101, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link102 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 332929 ≤ v)
    (left : q101 base v = a) (right : q101 base (v/577) = b)
    (arith : a - 577 * (b - 26940) = z) : q102 base v = z := by
  simpa only [q102, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link103 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 344569 ≤ v)
    (left : q102 base v = a) (right : q102 base (v/587) = b)
    (arith : a - 587 * (b - 27517) = z) : q103 base v = z := by
  simpa only [q103, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link104 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 351649 ≤ v)
    (left : q103 base v = a) (right : q103 base (v/593) = b)
    (arith : a - 593 * (b - 28104) = z) : q104 base v = z := by
  simpa only [q104, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link105 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 358801 ≤ v)
    (left : q104 base v = a) (right : q104 base (v/599) = b)
    (arith : a - 599 * (b - 28697) = z) : q105 base v = z := by
  simpa only [q105, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link106 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 361201 ≤ v)
    (left : q105 base v = a) (right : q105 base (v/601) = b)
    (arith : a - 601 * (b - 29296) = z) : q106 base v = z := by
  simpa only [q106, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link107 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 368449 ≤ v)
    (left : q106 base v = a) (right : q106 base (v/607) = b)
    (arith : a - 607 * (b - 29897) = z) : q107 base v = z := by
  simpa only [q107, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link108 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 375769 ≤ v)
    (left : q107 base v = a) (right : q107 base (v/613) = b)
    (arith : a - 613 * (b - 30504) = z) : q108 base v = z := by
  simpa only [q108, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link109 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 380689 ≤ v)
    (left : q108 base v = a) (right : q108 base (v/617) = b)
    (arith : a - 617 * (b - 31117) = z) : q109 base v = z := by
  simpa only [q109, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link110 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 383161 ≤ v)
    (left : q109 base v = a) (right : q109 base (v/619) = b)
    (arith : a - 619 * (b - 31734) = z) : q110 base v = z := by
  simpa only [q110, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link111 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 398161 ≤ v)
    (left : q110 base v = a) (right : q110 base (v/631) = b)
    (arith : a - 631 * (b - 32353) = z) : q111 base v = z := by
  simpa only [q111, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link112 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 410881 ≤ v)
    (left : q111 base v = a) (right : q111 base (v/641) = b)
    (arith : a - 641 * (b - 32984) = z) : q112 base v = z := by
  simpa only [q112, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link113 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 413449 ≤ v)
    (left : q112 base v = a) (right : q112 base (v/643) = b)
    (arith : a - 643 * (b - 33625) = z) : q113 base v = z := by
  simpa only [q113, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link114 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 418609 ≤ v)
    (left : q113 base v = a) (right : q113 base (v/647) = b)
    (arith : a - 647 * (b - 34268) = z) : q114 base v = z := by
  simpa only [q114, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link115 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 426409 ≤ v)
    (left : q114 base v = a) (right : q114 base (v/653) = b)
    (arith : a - 653 * (b - 34915) = z) : q115 base v = z := by
  simpa only [q115, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link116 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 434281 ≤ v)
    (left : q115 base v = a) (right : q115 base (v/659) = b)
    (arith : a - 659 * (b - 35568) = z) : q116 base v = z := by
  simpa only [q116, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link117 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 436921 ≤ v)
    (left : q116 base v = a) (right : q116 base (v/661) = b)
    (arith : a - 661 * (b - 36227) = z) : q117 base v = z := by
  simpa only [q117, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link118 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 452929 ≤ v)
    (left : q117 base v = a) (right : q117 base (v/673) = b)
    (arith : a - 673 * (b - 36888) = z) : q118 base v = z := by
  simpa only [q118, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link119 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 458329 ≤ v)
    (left : q118 base v = a) (right : q118 base (v/677) = b)
    (arith : a - 677 * (b - 37561) = z) : q119 base v = z := by
  simpa only [q119, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link120 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 466489 ≤ v)
    (left : q119 base v = a) (right : q119 base (v/683) = b)
    (arith : a - 683 * (b - 38238) = z) : q120 base v = z := by
  simpa only [q120, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link121 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 477481 ≤ v)
    (left : q120 base v = a) (right : q120 base (v/691) = b)
    (arith : a - 691 * (b - 38921) = z) : q121 base v = z := by
  simpa only [q121, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link122 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 491401 ≤ v)
    (left : q121 base v = a) (right : q121 base (v/701) = b)
    (arith : a - 701 * (b - 39612) = z) : q122 base v = z := by
  simpa only [q122, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link123 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 502681 ≤ v)
    (left : q122 base v = a) (right : q122 base (v/709) = b)
    (arith : a - 709 * (b - 40313) = z) : q123 base v = z := by
  simpa only [q123, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link124 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 516961 ≤ v)
    (left : q123 base v = a) (right : q123 base (v/719) = b)
    (arith : a - 719 * (b - 41022) = z) : q124 base v = z := by
  simpa only [q124, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link125 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 528529 ≤ v)
    (left : q124 base v = a) (right : q124 base (v/727) = b)
    (arith : a - 727 * (b - 41741) = z) : q125 base v = z := by
  simpa only [q125, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link126 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 537289 ≤ v)
    (left : q125 base v = a) (right : q125 base (v/733) = b)
    (arith : a - 733 * (b - 42468) = z) : q126 base v = z := by
  simpa only [q126, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link127 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 546121 ≤ v)
    (left : q126 base v = a) (right : q126 base (v/739) = b)
    (arith : a - 739 * (b - 43201) = z) : q127 base v = z := by
  simpa only [q127, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link128 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 552049 ≤ v)
    (left : q127 base v = a) (right : q127 base (v/743) = b)
    (arith : a - 743 * (b - 43940) = z) : q128 base v = z := by
  simpa only [q128, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link129 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 564001 ≤ v)
    (left : q128 base v = a) (right : q128 base (v/751) = b)
    (arith : a - 751 * (b - 44683) = z) : q129 base v = z := by
  simpa only [q129, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link130 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 573049 ≤ v)
    (left : q129 base v = a) (right : q129 base (v/757) = b)
    (arith : a - 757 * (b - 45434) = z) : q130 base v = z := by
  simpa only [q130, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link131 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 579121 ≤ v)
    (left : q130 base v = a) (right : q130 base (v/761) = b)
    (arith : a - 761 * (b - 46191) = z) : q131 base v = z := by
  simpa only [q131, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link132 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 591361 ≤ v)
    (left : q131 base v = a) (right : q131 base (v/769) = b)
    (arith : a - 769 * (b - 46952) = z) : q132 base v = z := by
  simpa only [q132, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link133 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 597529 ≤ v)
    (left : q132 base v = a) (right : q132 base (v/773) = b)
    (arith : a - 773 * (b - 47721) = z) : q133 base v = z := by
  simpa only [q133, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link134 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 619369 ≤ v)
    (left : q133 base v = a) (right : q133 base (v/787) = b)
    (arith : a - 787 * (b - 48494) = z) : q134 base v = z := by
  simpa only [q134, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link135 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 635209 ≤ v)
    (left : q134 base v = a) (right : q134 base (v/797) = b)
    (arith : a - 797 * (b - 49281) = z) : q135 base v = z := by
  simpa only [q135, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link136 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 654481 ≤ v)
    (left : q135 base v = a) (right : q135 base (v/809) = b)
    (arith : a - 809 * (b - 50078) = z) : q136 base v = z := by
  simpa only [q136, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link137 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 657721 ≤ v)
    (left : q136 base v = a) (right : q136 base (v/811) = b)
    (arith : a - 811 * (b - 50887) = z) : q137 base v = z := by
  simpa only [q137, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link138 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 674041 ≤ v)
    (left : q137 base v = a) (right : q137 base (v/821) = b)
    (arith : a - 821 * (b - 51698) = z) : q138 base v = z := by
  simpa only [q138, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link139 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 677329 ≤ v)
    (left : q138 base v = a) (right : q138 base (v/823) = b)
    (arith : a - 823 * (b - 52519) = z) : q139 base v = z := by
  simpa only [q139, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link140 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 683929 ≤ v)
    (left : q139 base v = a) (right : q139 base (v/827) = b)
    (arith : a - 827 * (b - 53342) = z) : q140 base v = z := by
  simpa only [q140, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link141 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 687241 ≤ v)
    (left : q140 base v = a) (right : q140 base (v/829) = b)
    (arith : a - 829 * (b - 54169) = z) : q141 base v = z := by
  simpa only [q141, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link142 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 703921 ≤ v)
    (left : q141 base v = a) (right : q141 base (v/839) = b)
    (arith : a - 839 * (b - 54998) = z) : q142 base v = z := by
  simpa only [q142, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link143 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 727609 ≤ v)
    (left : q142 base v = a) (right : q142 base (v/853) = b)
    (arith : a - 853 * (b - 55837) = z) : q143 base v = z := by
  simpa only [q143, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link144 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 734449 ≤ v)
    (left : q143 base v = a) (right : q143 base (v/857) = b)
    (arith : a - 857 * (b - 56690) = z) : q144 base v = z := by
  simpa only [q144, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link145 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 737881 ≤ v)
    (left : q144 base v = a) (right : q144 base (v/859) = b)
    (arith : a - 859 * (b - 57547) = z) : q145 base v = z := by
  simpa only [q145, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link146 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 744769 ≤ v)
    (left : q145 base v = a) (right : q145 base (v/863) = b)
    (arith : a - 863 * (b - 58406) = z) : q146 base v = z := by
  simpa only [q146, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link147 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 769129 ≤ v)
    (left : q146 base v = a) (right : q146 base (v/877) = b)
    (arith : a - 877 * (b - 59269) = z) : q147 base v = z := by
  simpa only [q147, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link148 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 776161 ≤ v)
    (left : q147 base v = a) (right : q147 base (v/881) = b)
    (arith : a - 881 * (b - 60146) = z) : q148 base v = z := by
  simpa only [q148, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link149 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 779689 ≤ v)
    (left : q148 base v = a) (right : q148 base (v/883) = b)
    (arith : a - 883 * (b - 61027) = z) : q149 base v = z := by
  simpa only [q149, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link150 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 786769 ≤ v)
    (left : q149 base v = a) (right : q149 base (v/887) = b)
    (arith : a - 887 * (b - 61910) = z) : q150 base v = z := by
  simpa only [q150, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link151 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 822649 ≤ v)
    (left : q150 base v = a) (right : q150 base (v/907) = b)
    (arith : a - 907 * (b - 62797) = z) : q151 base v = z := by
  simpa only [q151, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link152 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 829921 ≤ v)
    (left : q151 base v = a) (right : q151 base (v/911) = b)
    (arith : a - 911 * (b - 63704) = z) : q152 base v = z := by
  simpa only [q152, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link153 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 844561 ≤ v)
    (left : q152 base v = a) (right : q152 base (v/919) = b)
    (arith : a - 919 * (b - 64615) = z) : q153 base v = z := by
  simpa only [q153, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link154 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 863041 ≤ v)
    (left : q153 base v = a) (right : q153 base (v/929) = b)
    (arith : a - 929 * (b - 65534) = z) : q154 base v = z := by
  simpa only [q154, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link155 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 877969 ≤ v)
    (left : q154 base v = a) (right : q154 base (v/937) = b)
    (arith : a - 937 * (b - 66463) = z) : q155 base v = z := by
  simpa only [q155, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link156 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 885481 ≤ v)
    (left : q155 base v = a) (right : q155 base (v/941) = b)
    (arith : a - 941 * (b - 67400) = z) : q156 base v = z := by
  simpa only [q156, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link157 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 896809 ≤ v)
    (left : q156 base v = a) (right : q156 base (v/947) = b)
    (arith : a - 947 * (b - 68341) = z) : q157 base v = z := by
  simpa only [q157, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link158 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 908209 ≤ v)
    (left : q157 base v = a) (right : q157 base (v/953) = b)
    (arith : a - 953 * (b - 69288) = z) : q158 base v = z := by
  simpa only [q158, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link159 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 935089 ≤ v)
    (left : q158 base v = a) (right : q158 base (v/967) = b)
    (arith : a - 967 * (b - 70241) = z) : q159 base v = z := by
  simpa only [q159, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link160 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 942841 ≤ v)
    (left : q159 base v = a) (right : q159 base (v/971) = b)
    (arith : a - 971 * (b - 71208) = z) : q160 base v = z := by
  simpa only [q160, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link161 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 954529 ≤ v)
    (left : q160 base v = a) (right : q160 base (v/977) = b)
    (arith : a - 977 * (b - 72179) = z) : q161 base v = z := by
  simpa only [q161, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link162 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 966289 ≤ v)
    (left : q161 base v = a) (right : q161 base (v/983) = b)
    (arith : a - 983 * (b - 73156) = z) : q162 base v = z := by
  simpa only [q162, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link163 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 982081 ≤ v)
    (left : q162 base v = a) (right : q162 base (v/991) = b)
    (arith : a - 991 * (b - 74139) = z) : q163 base v = z := by
  simpa only [q163, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link164 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 994009 ≤ v)
    (left : q163 base v = a) (right : q163 base (v/997) = b)
    (arith : a - 997 * (b - 75130) = z) : q164 base v = z := by
  simpa only [q164, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link165 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 1018081 ≤ v)
    (left : q164 base v = a) (right : q164 base (v/1009) = b)
    (arith : a - 1009 * (b - 76127) = z) : q165 base v = z := by
  simpa only [q165, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link166 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 1026169 ≤ v)
    (left : q165 base v = a) (right : q165 base (v/1013) = b)
    (arith : a - 1013 * (b - 77136) = z) : q166 base v = z := by
  simpa only [q166, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link167 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 1038361 ≤ v)
    (left : q166 base v = a) (right : q166 base (v/1019) = b)
    (arith : a - 1019 * (b - 78149) = z) : q167 base v = z := by
  simpa only [q167, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link168 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 1042441 ≤ v)
    (left : q167 base v = a) (right : q167 base (v/1021) = b)
    (arith : a - 1021 * (b - 79168) = z) : q168 base v = z := by
  simpa only [q168, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link169 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 1062961 ≤ v)
    (left : q168 base v = a) (right : q168 base (v/1031) = b)
    (arith : a - 1031 * (b - 80189) = z) : q169 base v = z := by
  simpa only [q169, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link170 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 1067089 ≤ v)
    (left : q169 base v = a) (right : q169 base (v/1033) = b)
    (arith : a - 1033 * (b - 81220) = z) : q170 base v = z := by
  simpa only [q170, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link171 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 1079521 ≤ v)
    (left : q170 base v = a) (right : q170 base (v/1039) = b)
    (arith : a - 1039 * (b - 82253) = z) : q171 base v = z := by
  simpa only [q171, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link172 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 1100401 ≤ v)
    (left : q171 base v = a) (right : q171 base (v/1049) = b)
    (arith : a - 1049 * (b - 83292) = z) : q172 base v = z := by
  simpa only [q172, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link173 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 1104601 ≤ v)
    (left : q172 base v = a) (right : q172 base (v/1051) = b)
    (arith : a - 1051 * (b - 84341) = z) : q173 base v = z := by
  simpa only [q173, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link174 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 1125721 ≤ v)
    (left : q173 base v = a) (right : q173 base (v/1061) = b)
    (arith : a - 1061 * (b - 85392) = z) : q174 base v = z := by
  simpa only [q174, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link175 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 1129969 ≤ v)
    (left : q174 base v = a) (right : q174 base (v/1063) = b)
    (arith : a - 1063 * (b - 86453) = z) : q175 base v = z := by
  simpa only [q175, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link176 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 1142761 ≤ v)
    (left : q175 base v = a) (right : q175 base (v/1069) = b)
    (arith : a - 1069 * (b - 87516) = z) : q176 base v = z := by
  simpa only [q176, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link177 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 1181569 ≤ v)
    (left : q176 base v = a) (right : q176 base (v/1087) = b)
    (arith : a - 1087 * (b - 88585) = z) : q177 base v = z := by
  simpa only [q177, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link178 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 1190281 ≤ v)
    (left : q177 base v = a) (right : q177 base (v/1091) = b)
    (arith : a - 1091 * (b - 89672) = z) : q178 base v = z := by
  simpa only [q178, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link179 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 1194649 ≤ v)
    (left : q178 base v = a) (right : q178 base (v/1093) = b)
    (arith : a - 1093 * (b - 90763) = z) : q179 base v = z := by
  simpa only [q179, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link180 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 1203409 ≤ v)
    (left : q179 base v = a) (right : q179 base (v/1097) = b)
    (arith : a - 1097 * (b - 91856) = z) : q180 base v = z := by
  simpa only [q180, if_neg (Nat.not_lt.mpr hv), left, right] using arith

theorem link181 {base : ℕ → ℕ} {v a b z : ℕ} (hv : 1216609 ≤ v)
    (left : q180 base v = a) (right : q180 base (v/1103) = b)
    (arith : a - 1103 * (b - 92953) = z) : q181 base v = z := by
  simpa only [q181, if_neg (Nat.not_lt.mpr hv), left, right] using arith


end OMA.S_mo_212985.FourthSpecialized
