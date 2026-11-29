import PassosNumericosDoQuarto
import FastRoughWheel

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace OMA.S_mo_212985.FourthSpecialized

open RoughRecursion

private theorem leaf1 : q0 fastWheel 122121713 = 1704424391679257 := by rough_kernel_refl
private theorem leaf2 : q1 fastWheel 103333757 = 1109388553972280 := by rough_kernel_refl
private theorem leaf3 : q2 fastWheel 79019932 = 598839663596458 := by rough_kernel_refl
private theorem leaf4 : q3 fastWheel 70702044 = 451203202952275 := by rough_kernel_refl
private theorem leaf5 : q4 fastWheel 58406036 = 291704005394729 := by rough_kernel_refl
private theorem leaf6 : q5 fastWheel 46322029 = 175507976598638 := by rough_kernel_refl
private theorem leaf7 : q6 fastWheel 43333511 = 148296173060619 := by rough_kernel_refl
private theorem leaf8 : q7 fastWheel 36306455 = 100742014961413 := by rough_kernel_refl
private theorem leaf9 : q8 fastWheel 32764362 = 79826881496332 := by rough_kernel_refl
private theorem leaf10 : q9 fastWheel 31240438 = 70804139725667 := by rough_kernel_refl
private theorem leaf11 : q10 fastWheel 28581677 = 57887417500384 := by rough_kernel_refl
private theorem leaf12 : q11 fastWheel 25346016 = 44553855545049 := by rough_kernel_refl
private theorem leaf13 : q12 fastWheel 22768455 = 35273794531794 := by rough_kernel_refl
private theorem leaf14 : q13 fastWheel 22021948 = 32438261952094 := by rough_kernel_refl
private theorem leaf15 : q14 fastWheel 20049833 = 26445897548275 := by rough_kernel_refl
private theorem leaf16 : q15 fastWheel 18920265 = 23196465213726 := by rough_kernel_refl
private theorem leaf17 : q16 fastWheel 18401902 = 21631844847085 := by rough_kernel_refl
private theorem leaf18 : q17 fastWheel 17004289 = 18215678394517 := by rough_kernel_refl
private theorem leaf19 : q18 fastWheel 16184805 = 16292119555583 := by rough_kernel_refl
private theorem leaf20 : q19 fastWheel 15093694 = 13997735642995 := by rough_kernel_refl
private theorem leaf21 : q20 fastWheel 13848854 = 11651371552143 := by rough_kernel_refl
private theorem leaf22 : q21 fastWheel 13300384 = 10636385763733 := by rough_kernel_refl
private theorem leaf23 : q22 fastWheel 13042124 = 10126511107835 := by rough_kernel_refl
private theorem leaf24 : q23 fastWheel 12554568 = 9293315401610 := by rough_kernel_refl

theorem section0 (s0 : q0 fastWheel 1343338849 = 206235344676494008) :
    q24 fastWheel 1343338849 = 105451594470709823 := by
  have s1 : q1 fastWheel 1343338849 = 187486676368022368 := link1 (by decide) s0 leaf1 (by decide)
  have s2 : q2 fastWheel 1343338849 = 173064625166383092 := link2 (by decide) s1 leaf2 (by decide)
  have s3 : q3 fastWheel 1343338849 = 162884350885244003 := link3 (by decide) s2 leaf3 (by decide)
  have s4 : q4 fastWheel 1343338849 = 154311490029151880 := link4 (by decide) s3 leaf4 (by decide)
  have s5 : q5 fastWheel 1343338849 = 147602297905074884 := link5 (by decide) s4 leaf5 (by decide)
  have s6 : q6 fastWheel 1343338849 = 142512566583717282 := link6 (by decide) s5 leaf6 (by decide)
  have s7 : q7 fastWheel 1343338849 = 137915385218842092 := link7 (by decide) s6 leaf7 (by decide)
  have s8 : q8 fastWheel 1343338849 = 134187930665275731 := link8 (by decide) s7 leaf8 (by decide)
  have s9 : q9 fastWheel 1343338849 = 130915028523934196 := link9 (by decide) s8 leaf9 (by decide)
  have s10 : q10 fastWheel 1343338849 = 127870450515740749 := link10 (by decide) s9 leaf10 (by decide)
  have s11 : q11 fastWheel 1343338849 = 125149741893235908 := link11 (by decide) s10 leaf11 (by decide)
  have s12 : q12 fastWheel 1343338849 = 122788387549365695 := link12 (by decide) s11 leaf12 (by decide)
  have s13 : q13 fastWheel 1343338849 = 120707233672012328 := link13 (by decide) s12 leaf13 (by decide)
  have s14 : q14 fastWheel 1343338849 = 118728499692961434 := link14 (by decide) s13 leaf14 (by decide)
  have s15 : q15 fastWheel 1343338849 = 116956624557260576 := link15 (by decide) s14 leaf15 (by decide)
  have s16 : q16 fastWheel 1343338849 = 115309675527126358 := link16 (by decide) s15 leaf16 (by decide)
  have s17 : q17 fastWheel 1343338849 = 113730550853335800 := link17 (by decide) s16 leaf17 (by decide)
  have s18 : q18 fastWheel 1343338849 = 112291512260225205 := link18 (by decide) s17 leaf18 (by decide)
  have s19 : q19 fastWheel 1343338849 = 110939266337177469 := link19 (by decide) s18 leaf19 (by decide)
  have s20 : q20 fastWheel 1343338849 = 109693467865028700 := link20 (by decide) s19 leaf20 (by decide)
  have s21 : q21 fastWheel 1343338849 = 108563284824564240 := link21 (by decide) s20 leaf21 (by decide)
  have s22 : q22 fastWheel 1343338849 = 107489009862534267 := link22 (by decide) s21 leaf22 (by decide)
  have s23 : q23 fastWheel 1343338849 = 106445979218546845 := link23 (by decide) s22 leaf23 (by decide)
  have s24 : q24 fastWheel 1343338849 = 105451594470709823 := link24 (by decide) s23 leaf24 (by decide)
  exact s24

#print axioms section0

end OMA.S_mo_212985.FourthSpecialized
