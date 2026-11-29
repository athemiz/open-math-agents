import PassosNumericosDoQuarto
import FastRoughWheel

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace OMA.S_mo_212985.FourthSpecialized

open RoughRecursion

private theorem leaf169 : q168 fastWheel 1302947 = 62925991473 := by rough_kernel_refl
private theorem leaf170 : q169 fastWheel 1300424 = 62647718974 := by rough_kernel_refl
private theorem leaf171 : q170 fastWheel 1292915 = 61909736508 := by rough_kernel_refl
private theorem leaf172 : q171 fastWheel 1280589 = 60714808049 := by rough_kernel_refl
private theorem leaf173 : q172 fastWheel 1278153 = 60461246905 := by rough_kernel_refl
private theorem leaf174 : q173 fastWheel 1266106 = 59336143513 := by rough_kernel_refl
private theorem leaf175 : q174 fastWheel 1263724 = 59089598139 := by rough_kernel_refl
private theorem leaf176 : q175 fastWheel 1256631 = 58403965296 := by rough_kernel_refl
private theorem leaf177 : q176 fastWheel 1235822 = 56529113811 := by rough_kernel_refl
private theorem leaf178 : q177 fastWheel 1231291 = 56137148115 := by rough_kernel_refl
private theorem leaf179 : q178 fastWheel 1229038 = 55931884092 := by rough_kernel_refl
private theorem leaf180 : q179 fastWheel 1224556 = 55532050970 := by rough_kernel_refl
private theorem leaf181 : q180 fastWheel 1217895 = 54960553004 := by rough_kernel_refl

theorem section7 (s168 : q168 fastWheel 1343338849 = 73213468467680623) :
    q181 fastWheel 1343338849 = 72398750852640833 := by
  have s169 : q169 fastWheel 1343338849 = 73148591853146819 := link169 (by decide) s168 leaf169 (by decide)
  have s170 : q170 fastWheel 1343338849 = 73083876843346937 := link170 (by decide) s169 leaf170 (by decide)
  have s171 : q171 fastWheel 1343338849 = 73019552712575992 := link171 (by decide) s170 leaf171 (by decide)
  have s172 : q172 fastWheel 1343338849 = 72955862966305899 := link172 (by decide) s171 leaf172 (by decide)
  have s173 : q173 fastWheel 1343338849 = 72892318284451135 := link173 (by decide) s172 leaf173 (by decide)
  have s174 : q174 fastWheel 1343338849 = 72829362726784754 := link174 (by decide) s173 leaf174 (by decide)
  have s175 : q175 fastWheel 1343338849 = 72766550575862536 := link175 (by decide) s174 leaf175 (by decide)
  have s176 : q176 fastWheel 1343338849 = 72704116830515716 := link176 (by decide) s175 leaf176 (by decide)
  have s177 : q177 fastWheel 1343338849 = 72642669780095054 := link177 (by decide) s176 leaf177 (by decide)
  have s178 : q178 fastWheel 1343338849 = 72581424249333741 := link178 (by decide) s177 leaf178 (by decide)
  have s179 : q179 fastWheel 1343338849 = 72520290799225144 := link179 (by decide) s178 leaf179 (by decide)
  have s180 : q180 fastWheel 1343338849 = 72459372240077086 := link180 (by decide) s179 leaf180 (by decide)
  have s181 : q181 fastWheel 1343338849 = 72398750852640833 := link181 (by decide) s180 leaf181 (by decide)
  exact s181

#print axioms section7

end OMA.S_mo_212985.FourthSpecialized
