import PassosNumericosDoQuarto
import FastRoughWheel

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace OMA.S_mo_212985.FourthSpecialized

open RoughRecursion

private theorem leaf25 : q24 fastWheel 12324209 = 8873120049637 := by rough_kernel_refl
private theorem leaf26 : q25 fastWheel 11887954 = 8182280486398 := by rough_kernel_refl
private theorem leaf27 : q26 fastWheel 10577471 = 6422296774683 := by rough_kernel_refl
private theorem leaf28 : q27 fastWheel 10254495 = 5990359803748 := by rough_kernel_refl
private theorem leaf29 : q28 fastWheel 9805393 = 5437725074629 := by rough_kernel_refl
private theorem leaf30 : q29 fastWheel 9664308 = 5245670204826 := by rough_kernel_refl
private theorem leaf31 : q30 fastWheel 9015696 = 4535064555813 := by rough_kernel_refl
private theorem leaf32 : q31 fastWheel 8896283 = 4387831313120 := by rough_kernel_refl
private theorem leaf33 : q32 fastWheel 8556298 = 4033996553961 := by rough_kernel_refl
private theorem leaf34 : q33 fastWheel 8241342 = 3720776272808 := by rough_kernel_refl
private theorem leaf35 : q34 fastWheel 8043945 = 3524609078659 := by rough_kernel_refl
private theorem leaf36 : q35 fastWheel 7764964 = 3266833538190 := by rough_kernel_refl
private theorem leaf37 : q36 fastWheel 7504686 = 3035443522421 := by rough_kernel_refl
private theorem leaf38 : q37 fastWheel 7421761 = 2953553055010 := by rough_kernel_refl
private theorem leaf39 : q38 fastWheel 7033187 = 2639410192495 := by rough_kernel_refl
private theorem leaf40 : q39 fastWheel 6960304 = 2572405377294 := by rough_kernel_refl
private theorem leaf41 : q40 fastWheel 6818978 = 2456982196448 := by rough_kernel_refl
private theorem leaf42 : q41 fastWheel 6750446 = 2396256800849 := by rough_kernel_refl
private theorem leaf43 : q42 fastWheel 6366534 = 2121618237669 := by rough_kernel_refl
private theorem leaf44 : q43 fastWheel 6023941 = 1890618497279 := by rough_kernel_refl
private theorem leaf45 : q44 fastWheel 5917792 = 1816553676792 := by rough_kernel_refl
private theorem leaf46 : q45 fastWheel 5866108 = 1777038042734 := by rough_kernel_refl
private theorem leaf47 : q46 fastWheel 5765402 = 1709200341444 := by rough_kernel_refl
private theorem leaf48 : q47 fastWheel 5620664 = 1617320462087 := by rough_kernel_refl

theorem section1 (s24 : q24 fastWheel 1343338849 = 105451594470709823) :
    q48 fastWheel 1343338849 = 91240686615898105 := by
  have s25 : q25 fastWheel 1343338849 = 104484424385448829 := link25 (by decide) s24 leaf25 (by decide)
  have s26 : q26 fastWheel 1343338849 = 103559826690653095 := link26 (by decide) s25 leaf26 (by decide)
  have s27 : q27 fastWheel 1343338849 = 102744195000470665 := link27 (by decide) s26 leaf27 (by decide)
  have s28 : q28 fastWheel 1343338849 = 101959457866404997 := link28 (by decide) s27 leaf28 (by decide)
  have s29 : q29 fastWheel 1343338849 = 101214489531434411 := link29 (by decide) s28 leaf29 (by decide)
  have s30 : q30 fastWheel 1343338849 = 100485341373239929 := link30 (by decide) s29 leaf30 (by decide)
  have s31 : q31 fastWheel 1343338849 = 99809616754740715 := link31 (by decide) s30 leaf31 (by decide)
  have s32 : q32 fastWheel 1343338849 = 99147054226803271 := link32 (by decide) s31 leaf32 (by decide)
  have s33 : q33 fastWheel 1343338849 = 98513716768212433 := link33 (by decide) s32 leaf33 (by decide)
  have s34 : q34 fastWheel 1343338849 = 97907230236165921 := link34 (by decide) s33 leaf34 (by decide)
  have s35 : q35 fastWheel 1343338849 = 97318620520488617 := link35 (by decide) s34 leaf35 (by decide)
  have s36 : q36 fastWheel 1343338849 = 96753458318885869 := link36 (by decide) s35 leaf36 (by decide)
  have s37 : q37 fastWheel 1343338849 = 96210113928925083 := link37 (by decide) s36 leaf37 (by decide)
  have s38 : q38 fastWheel 1343338849 = 95675520826559419 := link38 (by decide) s37 leaf38 (by decide)
  have s39 : q39 fastWheel 1343338849 = 95171393480451251 := link39 (by decide) s38 leaf39 (by decide)
  have s40 : q40 fastWheel 1343338849 = 94674919243335643 := link40 (by decide) s39 leaf40 (by decide)
  have s41 : q41 fastWheel 1343338849 = 94190893751390094 := link41 (by decide) s40 leaf41 (by decide)
  have s42 : q42 fastWheel 1343338849 = 93714038648822715 := link42 (by decide) s41 leaf42 (by decide)
  have s43 : q43 fastWheel 1343338849 = 93266377201566453 := link43 (by decide) s42 leaf43 (by decide)
  have s44 : q44 fastWheel 1343338849 = 92844769277662910 := link44 (by decide) s43 leaf44 (by decide)
  have s45 : q45 fastWheel 1343338849 = 92432411594089173 := link45 (by decide) s44 leaf45 (by decide)
  have s46 : q46 fastWheel 1343338849 = 92025469883422439 := link46 (by decide) s45 leaf46 (by decide)
  have s47 : q47 fastWheel 1343338849 = 91627226205058248 := link47 (by decide) s46 leaf47 (by decide)
  have s48 : q48 fastWheel 1343338849 = 91240686615898105 := link48 (by decide) s47 leaf48 (by decide)
  exact s48

#print axioms section1

end OMA.S_mo_212985.FourthSpecialized
