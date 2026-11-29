import PassosNumericosDoQuarto
import FastRoughWheel

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace OMA.S_mo_212985.FourthSpecialized

open RoughRecursion

private theorem leaf145 : q144 fastWheel 1563840 = 93333903689 := by rough_kernel_refl
private theorem leaf146 : q145 fastWheel 1556591 = 92318824949 := by rough_kernel_refl
private theorem leaf147 : q146 fastWheel 1531743 = 89231019428 := by rough_kernel_refl
private theorem leaf148 : q147 fastWheel 1524788 = 88304098471 := by rough_kernel_refl
private theorem leaf149 : q148 fastWheel 1521335 = 87762282960 := by rough_kernel_refl
private theorem leaf150 : q149 fastWheel 1514474 = 86841336917 := by rough_kernel_refl
private theorem leaf151 : q150 fastWheel 1481079 = 82848396581 := by rough_kernel_refl
private theorem leaf152 : q151 fastWheel 1474576 = 81983626357 := by rough_kernel_refl
private theorem leaf153 : q152 fastWheel 1461739 = 80456085405 := by rough_kernel_refl
private theorem leaf154 : q153 fastWheel 1446005 = 78596174120 := by rough_kernel_refl
private theorem leaf155 : q154 fastWheel 1433659 = 77131712723 := by rough_kernel_refl
private theorem leaf156 : q155 fastWheel 1427565 = 76386980854 := by rough_kernel_refl
private theorem leaf157 : q156 fastWheel 1418520 = 75311701417 := by rough_kernel_refl
private theorem leaf158 : q157 fastWheel 1409589 = 74299631455 := by rough_kernel_refl
private theorem leaf159 : q158 fastWheel 1389181 = 72068951622 := by rough_kernel_refl
private theorem leaf160 : q159 fastWheel 1383459 = 71409342169 := by rough_kernel_refl
private theorem leaf161 : q160 fastWheel 1374962 = 70462431698 := by rough_kernel_refl
private theorem leaf162 : q161 fastWheel 1366570 = 69540597642 := by rough_kernel_refl
private theorem leaf163 : q162 fastWheel 1355538 = 68370877666 := by rough_kernel_refl
private theorem leaf164 : q163 fastWheel 1347380 = 67508026784 := by rough_kernel_refl
private theorem leaf165 : q164 fastWheel 1331356 = 65854799893 := by rough_kernel_refl
private theorem leaf166 : q165 fastWheel 1326099 = 65300107480 := by rough_kernel_refl
private theorem leaf167 : q166 fastWheel 1318291 = 64480254139 := by rough_kernel_refl
private theorem leaf168 : q167 fastWheel 1315708 = 64175183041 := by rough_kernel_refl

theorem section6 (s144 : q144 fastWheel 1343338849 = 74942066762159521) :
    q168 fastWheel 1343338849 = 73213468467680623 := by
  have s145 : q145 fastWheel 1343338849 = 74861892988323543 := link145 (by decide) s144 leaf145 (by decide)
  have s146 : q146 fastWheel 1343338849 = 74782221892796934 := link146 (by decide) s145 leaf146 (by decide)
  have s147 : q147 fastWheel 1343338849 = 74703966340737491 := link147 (by decide) s146 leaf147 (by decide)
  have s148 : q148 fastWheel 1343338849 = 74626170482973166 := link148 (by decide) s147 leaf148 (by decide)
  have s149 : q149 fastWheel 1343338849 = 74548676441006327 := link149 (by decide) s148 leaf149 (by decide)
  have s150 : q150 fastWheel 1343338849 = 74471648230075118 := link150 (by decide) s149 leaf150 (by decide)
  have s151 : q151 fastWheel 1343338849 = 74396504791333030 := link151 (by decide) s150 leaf151 (by decide)
  have s152 : q152 fastWheel 1343338849 = 74321817765756147 := link152 (by decide) s151 leaf152 (by decide)
  have s153 : q153 fastWheel 1343338849 = 74247878682650137 := link153 (by decide) s152 leaf153 (by decide)
  have s154 : q154 fastWheel 1343338849 = 74174862897773743 := link154 (by decide) s153 leaf154 (by decide)
  have s155 : q155 fastWheel 1343338849 = 74102590545228123 := link155 (by decide) s154 leaf155 (by decide)
  have s156 : q156 fastWheel 1343338849 = 74030710459667909 := link156 (by decide) s155 leaf156 (by decide)
  have s157 : q157 fastWheel 1343338849 = 73959390343144937 := link157 (by decide) s156 leaf157 (by decide)
  have s158 : q158 fastWheel 1343338849 = 73888582860399786 := link158 (by decide) s157 leaf158 (by decide)
  have s159 : q159 fastWheel 1343338849 = 73818892252104359 := link159 (by decide) s158 leaf159 (by decide)
  have s160 : q160 fastWheel 1343338849 = 73749553850001228 := link160 (by decide) s159 leaf160 (by decide)
  have s161 : q161 fastWheel 1343338849 = 73680712124751165 := link161 (by decide) s160 leaf161 (by decide)
  have s162 : q162 fastWheel 1343338849 = 73612353789181427 := link162 (by decide) s161 leaf162 (by decide)
  have s163 : q163 fastWheel 1343338849 = 73544598322886170 := link163 (by decide) s162 leaf163 (by decide)
  have s164 : q164 fastWheel 1343338849 = 73477292895087132 := link164 (by decide) s163 leaf164 (by decide)
  have s165 : q165 fastWheel 1343338849 = 73410845478807238 := link165 (by decide) s164 leaf165 (by decide)
  have s166 : q166 fastWheel 1343338849 = 73344696548068766 := link166 (by decide) s165 leaf166 (by decide)
  have s167 : q167 fastWheel 1343338849 = 73278991248734956 := link167 (by decide) s166 leaf167 (by decide)
  have s168 : q168 fastWheel 1343338849 = 73213468467680623 := link168 (by decide) s167 leaf168 (by decide)
  exact s168

#print axioms section6

end OMA.S_mo_212985.FourthSpecialized
