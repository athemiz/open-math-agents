import PassosNumericosDoQuarto
import FastRoughWheel

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace OMA.S_mo_212985.FourthSpecialized

open RoughRecursion

private theorem leaf49 : q48 fastWheel 5574020 = 1583778396960 := by rough_kernel_refl
private theorem leaf50 : q49 fastWheel 5351947 = 1453762776071 := by rough_kernel_refl
private theorem leaf51 : q50 fastWheel 5226999 = 1380864354592 := by rough_kernel_refl
private theorem leaf52 : q51 fastWheel 5107752 = 1313080192899 := by rough_kernel_refl
private theorem leaf53 : q52 fastWheel 4993824 = 1250205526582 := by rough_kernel_refl
private theorem leaf54 : q53 fastWheel 4956969 = 1226845659775 := by rough_kernel_refl
private theorem leaf55 : q54 fastWheel 4849598 = 1169262596770 := by rough_kernel_refl
private theorem leaf56 : q55 fastWheel 4780565 = 1131691031253 := by rough_kernel_refl
private theorem leaf57 : q56 fastWheel 4746780 = 1111493026145 := by rough_kernel_refl
private theorem leaf58 : q57 fastWheel 4584774 = 1032530645606 := by rough_kernel_refl
private theorem leaf59 : q58 fastWheel 4375696 = 936529629141 := by rough_kernel_refl
private theorem leaf60 : q59 fastWheel 4319417 = 909248147017 := by rough_kernel_refl
private theorem leaf61 : q60 fastWheel 4291817 = 894223810373 := by rough_kernel_refl
private theorem leaf62 : q61 fastWheel 4237661 = 868633446771 := by rough_kernel_refl
private theorem leaf63 : q62 fastWheel 4058425 = 793513098673 := by rough_kernel_refl
private theorem leaf64 : q63 fastWheel 3986168 = 762636074101 := by rough_kernel_refl
private theorem leaf65 : q64 fastWheel 3871293 = 716643505511 := by rough_kernel_refl
private theorem leaf66 : q65 fastWheel 3849108 = 706025492346 := by rough_kernel_refl
private theorem leaf67 : q66 fastWheel 3805492 = 687579878806 := by rough_kernel_refl
private theorem leaf68 : q67 fastWheel 3741890 = 662412686705 := by rough_kernel_refl
private theorem leaf69 : q68 fastWheel 3660323 = 631431508147 := by rough_kernel_refl
private theorem leaf70 : q69 fastWheel 3601444 = 609081741201 := by rough_kernel_refl
private theorem leaf71 : q70 fastWheel 3544429 = 587827398193 := by rough_kernel_refl
private theorem leaf72 : q71 fastWheel 3507412 = 573771578424 := by rough_kernel_refl

theorem section2 (s48 : q48 fastWheel 1343338849 = 91240686615898105) :
    q72 fastWheel 1343338849 = 84343859205306681 := by
  have s49 : q49 fastWheel 1343338849 = 90858996023577694 := link49 (by decide) s48 leaf49 (by decide)
  have s50 : q50 fastWheel 1343338849 = 90494101568247203 := link50 (by decide) s49 leaf50 (by decide)
  have s51 : q51 fastWheel 1343338849 = 90139219430679876 := link51 (by decide) s50 leaf51 (by decide)
  have s52 : q52 fastWheel 1343338849 = 89793879341614333 := link52 (by decide) s51 leaf52 (by decide)
  have s53 : q53 fastWheel 1343338849 = 89457574056739444 := link53 (by decide) s52 leaf53 (by decide)
  have s54 : q54 fastWheel 1343338849 = 89125098884802189 := link54 (by decide) s53 leaf54 (by decide)
  have s55 : q55 fastWheel 1343338849 = 88801213147474956 := link55 (by decide) s54 leaf55 (by decide)
  have s56 : q56 fastWheel 1343338849 = 88483207969777321 := link56 (by decide) s55 leaf56 (by decide)
  have s57 : q57 fastWheel 1343338849 = 88168655445557103 := link57 (by decide) s56 leaf57 (by decide)
  have s58 : q58 fastWheel 1343338849 = 87866123968733271 := link58 (by decide) s57 leaf58 (by decide)
  have s59 : q59 fastWheel 1343338849 = 87578609375127409 := link59 (by decide) s58 leaf59 (by decide)
  have s60 : q60 fastWheel 1343338849 = 87295833204074124 := link60 (by decide) s59 leaf60 (by decide)
  have s61 : q61 fastWheel 1343338849 = 87015941154210884 := link61 (by decide) s60 leaf61 (by decide)
  have s62 : q62 fastWheel 1343338849 = 86740584354502779 := link62 (by decide) s61 leaf62 (by decide)
  have s63 : q63 fastWheel 1343338849 = 86477931521994129 := link63 (by decide) s62 leaf63 (by decide)
  have s64 : q64 fastWheel 1343338849 = 86220923168342890 := link64 (by decide) s63 leaf64 (by decide)
  have s65 : q65 fastWheel 1343338849 = 85972247875466850 := link65 (by decide) s64 leaf65 (by decide)
  have s66 : q66 fastWheel 1343338849 = 85725844982315858 := link66 (by decide) s65 leaf66 (by decide)
  have s67 : q67 fastWheel 1343338849 = 85483129288940451 := link67 (by decide) s66 leaf67 (by decide)
  have s68 : q68 fastWheel 1343338849 = 85245323138448516 := link68 (by decide) s67 leaf68 (by decide)
  have s69 : q69 fastWheel 1343338849 = 85013587779215400 := link69 (by decide) s68 leaf69 (by decide)
  have s70 : q70 fastWheel 1343338849 = 84786400294210745 := link70 (by decide) s69 leaf70 (by decide)
  have s71 : q71 fastWheel 1343338849 = 84563613714972079 := link71 (by decide) s70 leaf71 (by decide)
  have s72 : q72 fastWheel 1343338849 = 84343859205306681 := link72 (by decide) s71 leaf72 (by decide)
  exact s72

#print axioms section2

end OMA.S_mo_212985.FourthSpecialized
