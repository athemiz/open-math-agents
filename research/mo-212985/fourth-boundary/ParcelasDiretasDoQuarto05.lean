import PassosNumericosDoQuarto
import FastRoughWheel

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace OMA.S_mo_212985.FourthSpecialized

open RoughRecursion

private theorem leaf121 : q120 fastWheel 1944050 = 152181636555 := by rough_kernel_refl
private theorem leaf122 : q121 fastWheel 1916317 = 147456790153 := by rough_kernel_refl
private theorem leaf123 : q122 fastWheel 1894695 = 143757601647 := by rough_kernel_refl
private theorem leaf124 : q123 fastWheel 1868343 = 139424480450 := by rough_kernel_refl
private theorem leaf125 : q124 fastWheel 1847783 = 135976176893 := by rough_kernel_refl
private theorem leaf126 : q125 fastWheel 1832658 = 133477483740 := by rough_kernel_refl
private theorem leaf127 : q126 fastWheel 1817779 = 130971454643 := by rough_kernel_refl
private theorem leaf128 : q127 fastWheel 1807993 = 129260282536 := by rough_kernel_refl
private theorem leaf129 : q128 fastWheel 1788733 = 126219885047 := by rough_kernel_refl
private theorem leaf130 : q129 fastWheel 1774555 = 123931924956 := by rough_kernel_refl
private theorem leaf131 : q130 fastWheel 1765228 = 122353245768 := by rough_kernel_refl
private theorem leaf132 : q131 fastWheel 1746864 = 119534291635 := by rough_kernel_refl
private theorem leaf133 : q132 fastWheel 1737825 = 118061056573 := by rough_kernel_refl
private theorem leaf134 : q133 fastWheel 1706910 = 113658183859 := by rough_kernel_refl
private theorem leaf135 : q134 fastWheel 1685494 = 110562060339 := by rough_kernel_refl
private theorem leaf136 : q135 fastWheel 1660493 = 107041839038 := by rough_kernel_refl
private theorem leaf137 : q136 fastWheel 1656398 = 106334286232 := by rough_kernel_refl
private theorem leaf138 : q137 fastWheel 1636222 = 103539526083 := by rough_kernel_refl
private theorem leaf139 : q138 fastWheel 1632246 = 102834847153 := by rough_kernel_refl
private theorem leaf140 : q139 fastWheel 1624351 = 101634032512 := by rough_kernel_refl
private theorem leaf141 : q140 fastWheel 1620432 = 100957574691 := by rough_kernel_refl
private theorem leaf142 : q141 fastWheel 1601119 = 98342596431 := by rough_kernel_refl
private theorem leaf143 : q142 fastWheel 1574840 = 94984222673 := by rough_kernel_refl
private theorem leaf144 : q143 fastWheel 1567489 = 93935927670 := by rough_kernel_refl

theorem section5 (s120 : q120 fastWheel 1343338849 = 77139003573244544) :
    q144 fastWheel 1343338849 = 74942066762159521 := by
  have s121 : q121 fastWheel 1343338849 = 77033846089279450 := link121 (by decide) s120 leaf121 (by decide)
  have s122 : q122 fastWheel 1343338849 = 76930478907150209 := link122 (by decide) s121 leaf122 (by decide)
  have s123 : q123 fastWheel 1343338849 = 76828554796164403 := link123 (by decide) s122 leaf123 (by decide)
  have s124 : q124 fastWheel 1343338849 = 76728308624215671 := link124 (by decide) s123 leaf124 (by decide)
  have s125 : q125 fastWheel 1343338849 = 76629453973960167 := link125 (by decide) s124 leaf125 (by decide)
  have s126 : q126 fastWheel 1343338849 = 76531615009507791 := link126 (by decide) s125 leaf126 (by decide)
  have s127 : q127 fastWheel 1343338849 = 76434827136452153 := link127 (by decide) s126 leaf127 (by decide)
  have s128 : q128 fastWheel 1343338849 = 76338786779175325 := link128 (by decide) s127 leaf128 (by decide)
  have s129 : q129 fastWheel 1343338849 = 76243995679061961 := link129 (by decide) s128 leaf129 (by decide)
  have s130 : q130 fastWheel 1343338849 = 76150179246263807 := link130 (by decide) s129 leaf130 (by decide)
  have s131 : q131 fastWheel 1343338849 = 76057068461385710 := link131 (by decide) s130 leaf131 (by decide)
  have s132 : q132 fastWheel 1343338849 = 75965146627224483 := link132 (by decide) s131 leaf132 (by decide)
  have s133 : q133 fastWheel 1343338849 = 75873885467381887 := link133 (by decide) s132 leaf133 (by decide)
  have s134 : q134 fastWheel 1343338849 = 75784436514849632 := link134 (by decide) s133 leaf134 (by decide)
  have s135 : q135 fastWheel 1343338849 = 75696318592036406 := link135 (by decide) s134 leaf135 (by decide)
  have s136 : q136 fastWheel 1343338849 = 75609721784767766 := link136 (by decide) s135 leaf136 (by decide)
  have s137 : q137 fastWheel 1343338849 = 75523484719902971 := link137 (by decide) s136 leaf137 (by decide)
  have s138 : q138 fastWheel 1343338849 = 75438478811432886 := link138 (by decide) s137 leaf138 (by decide)
  have s139 : q139 fastWheel 1343338849 = 75353845775449104 := link139 (by decide) s138 leaf139 (by decide)
  have s140 : q140 fastWheel 1343338849 = 75269794474675514 := link140 (by decide) s139 leaf140 (by decide)
  have s141 : q141 fastWheel 1343338849 = 75186100690162776 := link141 (by decide) s140 leaf141 (by decide)
  have s142 : q142 fastWheel 1343338849 = 75103591297900489 := link142 (by decide) s141 leaf142 (by decide)
  have s143 : q143 fastWheel 1343338849 = 75022569803589381 := link143 (by decide) s142 leaf143 (by decide)
  have s144 : q144 fastWheel 1343338849 = 74942066762159521 := link144 (by decide) s143 leaf144 (by decide)
  exact s144

#print axioms section5

end OMA.S_mo_212985.FourthSpecialized
