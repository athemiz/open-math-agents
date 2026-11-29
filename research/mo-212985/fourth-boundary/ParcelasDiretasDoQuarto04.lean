import PassosNumericosDoQuarto
import FastRoughWheel

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace OMA.S_mo_212985.FourthSpecialized

open RoughRecursion

private theorem leaf97 : q96 fastWheel 2455829 = 259308730356 := by rough_kernel_refl
private theorem leaf98 : q97 fastWheel 2411739 = 249290113279 := by rough_kernel_refl
private theorem leaf99 : q98 fastWheel 2386037 = 243283196312 := by rough_kernel_refl
private theorem leaf100 : q99 fastWheel 2360876 = 237514161099 := by rough_kernel_refl
private theorem leaf101 : q100 fastWheel 2352607 = 235204303860 := by rough_kernel_refl
private theorem leaf102 : q101 fastWheel 2328143 = 229721719844 := by rough_kernel_refl
private theorem leaf103 : q102 fastWheel 2288481 = 221297297902 := by rough_kernel_refl
private theorem leaf104 : q103 fastWheel 2265326 = 216215350188 := by rough_kernel_refl
private theorem leaf105 : q104 fastWheel 2242635 = 211273038795 := by rough_kernel_refl
private theorem leaf106 : q105 fastWheel 2235172 = 209362145458 := by rough_kernel_refl
private theorem leaf107 : q106 fastWheel 2213078 = 204671888859 := by rough_kernel_refl
private theorem leaf108 : q107 fastWheel 2191417 = 200130744374 := by rough_kernel_refl
private theorem leaf109 : q108 fastWheel 2177210 = 197024890690 := by rough_kernel_refl
private theorem leaf110 : q109 fastWheel 2170175 = 195263772199 := by rough_kernel_refl
private theorem leaf111 : q110 fastWheel 2128904 = 187351096987 := by rough_kernel_refl
private theorem leaf112 : q111 fastWheel 2095692 = 181012771838 := by rough_kernel_refl
private theorem leaf113 : q112 fastWheel 2089173 = 179458964065 := by rough_kernel_refl
private theorem leaf114 : q113 fastWheel 2076257 = 176786943438 := by rough_kernel_refl
private theorem leaf115 : q114 fastWheel 2057180 = 173109349646 := by rough_kernel_refl
private theorem leaf116 : q115 fastWheel 2038450 = 169542324122 := by rough_kernel_refl
private theorem leaf117 : q116 fastWheel 2032282 = 168096091207 := by rough_kernel_refl
private theorem leaf118 : q117 fastWheel 1996045 = 161635124374 := by rough_kernel_refl
private theorem leaf119 : q118 fastWheel 1984252 = 159345816733 := by rough_kernel_refl
private theorem leaf120 : q119 fastWheel 1966821 = 156179867133 := by rough_kernel_refl

theorem section4 (s96 : q96 fastWheel 1343338849 = 80081739413148378) :
    q120 fastWheel 1343338849 = 77139003573244544 := by
  have s97 : q97 fastWheel 1343338849 = 79939897550844397 := link97 (by decide) s96 leaf97 (by decide)
  have s98 : q98 fastWheel 1343338849 = 79801042971494754 := link98 (by decide) s97 leaf98 (by decide)
  have s99 : q99 fastWheel 1343338849 = 79664074546179529 := link99 (by decide) s98 leaf99 (by decide)
  have s100 : q100 fastWheel 1343338849 = 79528929003194398 := link100 (by decide) s99 leaf100 (by decide)
  have s101 : q101 fastWheel 1343338849 = 79394627360747037 := link101 (by decide) s100 leaf101 (by decide)
  have s102 : q102 fastWheel 1343338849 = 79262077943941429 := link102 (by decide) s101 leaf102 (by decide)
  have s103 : q103 fastWheel 1343338849 = 79132176446225434 := link103 (by decide) s102 leaf103 (by decide)
  have s104 : q104 fastWheel 1343338849 = 79003960760229622 := link104 (by decide) s103 leaf104 (by decide)
  have s105 : q105 fastWheel 1343338849 = 78877408227180920 := link105 (by decide) s104 leaf105 (by decide)
  have s106 : q106 fastWheel 1343338849 = 78751581595367558 := link106 (by decide) s105 leaf106 (by decide)
  have s107 : q107 fastWheel 1343338849 = 78627345776977624 := link107 (by decide) s106 leaf107 (by decide)
  have s108 : q108 fastWheel 1343338849 = 78504665649375314 := link108 (by decide) s107 leaf108 (by decide)
  have s109 : q109 fastWheel 1343338849 = 78383101311018773 := link109 (by decide) s108 leaf109 (by decide)
  have s110 : q110 fastWheel 1343338849 = 78262233055670938 := link110 (by decide) s109 leaf110 (by decide)
  have s111 : q111 fastWheel 1343338849 = 78144014533886884 := link111 (by decide) s110 leaf111 (by decide)
  have s112 : q112 fastWheel 1343338849 = 78027985368281470 := link112 (by decide) s111 leaf112 (by decide)
  have s113 : q113 fastWheel 1343338849 = 77912593276008550 := link113 (by decide) s112 leaf113 (by decide)
  have s114 : q114 fastWheel 1343338849 = 77798212145775560 := link114 (by decide) s113 leaf114 (by decide)
  have s115 : q115 fastWheel 1343338849 = 77685171763256217 := link115 (by decide) s114 leaf115 (by decide)
  have s116 : q116 fastWheel 1343338849 = 77573443395099131 := link116 (by decide) s115 leaf116 (by decide)
  have s117 : q117 fastWheel 1343338849 = 77462331902757351 := link117 (by decide) s116 leaf117 (by decide)
  have s118 : q118 fastWheel 1343338849 = 77353551488879273 := link118 (by decide) s117 leaf118 (by decide)
  have s119 : q119 fastWheel 1343338849 = 77245674396379829 := link119 (by decide) s118 leaf119 (by decide)
  have s120 : q120 fastWheel 1343338849 = 77139003573244544 := link120 (by decide) s119 leaf120 (by decide)
  exact s120

#print axioms section4

end OMA.S_mo_212985.FourthSpecialized
