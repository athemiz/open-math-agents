import Mathlib.NumberTheory.LucasPrimality

set_option maxRecDepth 160000
set_option maxHeartbeats 0

namespace OMA.S_mo_212985.SixthPrimality


private theorem squarePower {e v w : ℕ} (prev : (6 : ZMod 2983842709) ^ e = (v : ZMod 2983842709))
    (answer : (v : ZMod 2983842709) * v = (w : ZMod 2983842709)) :
    (6 : ZMod 2983842709) ^ (e+e) = (w : ZMod 2983842709) := by
  rw [pow_add, prev]
  exact answer

private theorem squareMulPower {e v w : ℕ} (prev : (6 : ZMod 2983842709) ^ e = (v : ZMod 2983842709))
    (answer : (v : ZMod 2983842709) * v * 6 = (w : ZMod 2983842709)) :
    (6 : ZMod 2983842709) ^ (e+e+1) = (w : ZMod 2983842709) := by
  rw [pow_succ, pow_add, prev]
  exact answer

private theorem power0 : (6 : ZMod 2983842709) ^ (0 : ℕ) = ((1 : ℕ) : ZMod 2983842709) := rfl
private theorem power1 : (6 : ZMod 2983842709) ^ (1 : ℕ) = ((6 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 0) (v := 1) (w := 6) power0 (by decide)
private theorem power2 : (6 : ZMod 2983842709) ^ (2 : ℕ) = ((36 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 1) (v := 6) (w := 36) power1 (by decide)
private theorem power5 : (6 : ZMod 2983842709) ^ (5 : ℕ) = ((7776 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 2) (v := 36) (w := 7776) power2 (by decide)
private theorem power11 : (6 : ZMod 2983842709) ^ (11 : ℕ) = ((362797056 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 5) (v := 7776) (w := 362797056) power5 (by decide)
private theorem power22 : (6 : ZMod 2983842709) ^ (22 : ℕ) = ((780281361 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 11) (v := 362797056) (w := 780281361) power11 (by decide)
private theorem power44 : (6 : ZMod 2983842709) ^ (44 : ℕ) = ((2177047764 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 22) (v := 780281361) (w := 2177047764) power22 (by decide)
private theorem power88 : (6 : ZMod 2983842709) ^ (88 : ℕ) = ((2289345260 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 44) (v := 2177047764) (w := 2289345260) power44 (by decide)
private theorem power177 : (6 : ZMod 2983842709) ^ (177 : ℕ) = ((974972437 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 88) (v := 2289345260) (w := 974972437) power88 (by decide)
private theorem power355 : (6 : ZMod 2983842709) ^ (355 : ℕ) = ((167974528 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 177) (v := 974972437) (w := 167974528) power177 (by decide)
private theorem power711 : (6 : ZMod 2983842709) ^ (711 : ℕ) = ((722365527 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 355) (v := 167974528) (w := 722365527) power355 (by decide)
private theorem power1422 : (6 : ZMod 2983842709) ^ (1422 : ℕ) = ((334459945 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 711) (v := 722365527) (w := 334459945) power711 (by decide)
private theorem power2845 : (6 : ZMod 2983842709) ^ (2845 : ℕ) = ((1622202984 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 1422) (v := 334459945) (w := 1622202984) power1422 (by decide)
private theorem power5691 : (6 : ZMod 2983842709) ^ (5691 : ℕ) = ((2595494360 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 2845) (v := 1622202984) (w := 2595494360) power2845 (by decide)
private theorem power11382 : (6 : ZMod 2983842709) ^ (11382 : ℕ) = ((1375513337 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 5691) (v := 2595494360) (w := 1375513337) power5691 (by decide)
private theorem power22764 : (6 : ZMod 2983842709) ^ (22764 : ℕ) = ((2513667029 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 11382) (v := 1375513337) (w := 2513667029) power11382 (by decide)
private theorem power45529 : (6 : ZMod 2983842709) ^ (45529 : ℕ) = ((2162938313 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 22764) (v := 2513667029) (w := 2162938313) power22764 (by decide)
private theorem power91059 : (6 : ZMod 2983842709) ^ (91059 : ℕ) = ((1857829816 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 45529) (v := 2162938313) (w := 1857829816) power45529 (by decide)
private theorem power182119 : (6 : ZMod 2983842709) ^ (182119 : ℕ) = ((865523121 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 91059) (v := 1857829816) (w := 865523121) power91059 (by decide)
private theorem power364238 : (6 : ZMod 2983842709) ^ (364238 : ℕ) = ((2850259973 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 182119) (v := 865523121) (w := 2850259973) power182119 (by decide)
private theorem power728477 : (6 : ZMod 2983842709) ^ (728477 : ℕ) = ((1186642462 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 364238) (v := 2850259973) (w := 1186642462) power364238 (by decide)
private theorem power1456954 : (6 : ZMod 2983842709) ^ (1456954 : ℕ) = ((686224941 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 728477) (v := 1186642462) (w := 686224941) power728477 (by decide)
private theorem power2913908 : (6 : ZMod 2983842709) ^ (2913908 : ℕ) = ((2136005935 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 1456954) (v := 686224941) (w := 2136005935) power1456954 (by decide)
private theorem power5827817 : (6 : ZMod 2983842709) ^ (5827817 : ℕ) = ((1599053000 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 2913908) (v := 2136005935) (w := 1599053000) power2913908 (by decide)
private theorem power11655635 : (6 : ZMod 2983842709) ^ (11655635 : ℕ) = ((2165016801 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 5827817) (v := 1599053000) (w := 2165016801) power5827817 (by decide)
private theorem power23311271 : (6 : ZMod 2983842709) ^ (23311271 : ℕ) = ((681985065 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 11655635) (v := 2165016801) (w := 681985065) power11655635 (by decide)
private theorem power46622542 : (6 : ZMod 2983842709) ^ (46622542 : ℕ) = ((2155151738 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 23311271) (v := 681985065) (w := 2155151738) power23311271 (by decide)
private theorem power93245084 : (6 : ZMod 2983842709) ^ (93245084 : ℕ) = ((2447482814 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 46622542) (v := 2155151738) (w := 2447482814) power46622542 (by decide)
private theorem power186490169 : (6 : ZMod 2983842709) ^ (186490169 : ℕ) = ((1226018407 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 93245084) (v := 2447482814) (w := 1226018407) power93245084 (by decide)
private theorem power372980338 : (6 : ZMod 2983842709) ^ (372980338 : ℕ) = ((790653874 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 186490169) (v := 1226018407) (w := 790653874) power186490169 (by decide)
private theorem power745960677 : (6 : ZMod 2983842709) ^ (745960677 : ℕ) = ((697787038 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 372980338) (v := 790653874) (w := 697787038) power372980338 (by decide)
private theorem power1491921354 : (6 : ZMod 2983842709) ^ (1491921354 : ℕ) = ((2983842708 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 745960677) (v := 697787038) (w := 2983842708) power745960677 (by decide)
private theorem power2983842708 : (6 : ZMod 2983842709) ^ (2983842708 : ℕ) = ((1 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 1491921354) (v := 2983842708) (w := 1) power1491921354 (by decide)
private theorem power3 : (6 : ZMod 2983842709) ^ (3 : ℕ) = ((216 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 1) (v := 6) (w := 216) power1 (by decide)
private theorem power7 : (6 : ZMod 2983842709) ^ (7 : ℕ) = ((279936 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 3) (v := 216) (w := 279936) power3 (by decide)
private theorem power14 : (6 : ZMod 2983842709) ^ (14 : ℕ) = ((784253662 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 7) (v := 279936) (w := 784253662) power7 (by decide)
private theorem power29 : (6 : ZMod 2983842709) ^ (29 : ℕ) = ((2605245969 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 14) (v := 784253662) (w := 2605245969) power14 (by decide)
private theorem power59 : (6 : ZMod 2983842709) ^ (59 : ℕ) = ((1720486535 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 29) (v := 2605245969) (w := 1720486535) power29 (by decide)
private theorem power118 : (6 : ZMod 2983842709) ^ (118 : ℕ) = ((834467822 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 59) (v := 1720486535) (w := 834467822) power59 (by decide)
private theorem power237 : (6 : ZMod 2983842709) ^ (237 : ℕ) = ((870362769 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 118) (v := 834467822) (w := 870362769) power118 (by decide)
private theorem power474 : (6 : ZMod 2983842709) ^ (474 : ℕ) = ((1750454886 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 237) (v := 870362769) (w := 1750454886) power237 (by decide)
private theorem power948 : (6 : ZMod 2983842709) ^ (948 : ℕ) = ((2641732770 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 474) (v := 1750454886) (w := 2641732770) power474 (by decide)
private theorem power1897 : (6 : ZMod 2983842709) ^ (1897 : ℕ) = ((981436284 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 948) (v := 2641732770) (w := 981436284) power948 (by decide)
private theorem power3794 : (6 : ZMod 2983842709) ^ (3794 : ℕ) = ((2428954672 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 1897) (v := 981436284) (w := 2428954672) power1897 (by decide)
private theorem power7588 : (6 : ZMod 2983842709) ^ (7588 : ℕ) = ((654775690 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 3794) (v := 2428954672) (w := 654775690) power3794 (by decide)
private theorem power15176 : (6 : ZMod 2983842709) ^ (15176 : ℕ) = ((2454342850 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 7588) (v := 654775690) (w := 2454342850) power7588 (by decide)
private theorem power30353 : (6 : ZMod 2983842709) ^ (30353 : ℕ) = ((2154276574 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 15176) (v := 2454342850) (w := 2154276574) power15176 (by decide)
private theorem power60706 : (6 : ZMod 2983842709) ^ (60706 : ℕ) = ((774864577 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 30353) (v := 2154276574) (w := 774864577) power30353 (by decide)
private theorem power121412 : (6 : ZMod 2983842709) ^ (121412 : ℕ) = ((1795506484 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 60706) (v := 774864577) (w := 1795506484) power60706 (by decide)
private theorem power242825 : (6 : ZMod 2983842709) ^ (242825 : ℕ) = ((466461320 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 121412) (v := 1795506484) (w := 466461320) power121412 (by decide)
private theorem power485651 : (6 : ZMod 2983842709) ^ (485651 : ℕ) = ((1703785232 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 242825) (v := 466461320) (w := 1703785232) power242825 (by decide)
private theorem power971302 : (6 : ZMod 2983842709) ^ (971302 : ℕ) = ((894604958 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 485651) (v := 1703785232) (w := 894604958) power485651 (by decide)
private theorem power1942605 : (6 : ZMod 2983842709) ^ (1942605 : ℕ) = ((1432449783 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 971302) (v := 894604958) (w := 1432449783) power971302 (by decide)
private theorem power3885211 : (6 : ZMod 2983842709) ^ (3885211 : ℕ) = ((2675725377 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 1942605) (v := 1432449783) (w := 2675725377) power1942605 (by decide)
private theorem power7770423 : (6 : ZMod 2983842709) ^ (7770423 : ℕ) = ((2254882610 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 3885211) (v := 2675725377) (w := 2254882610) power3885211 (by decide)
private theorem power15540847 : (6 : ZMod 2983842709) ^ (15540847 : ℕ) = ((1454639756 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 7770423) (v := 2254882610) (w := 1454639756) power7770423 (by decide)
private theorem power31081694 : (6 : ZMod 2983842709) ^ (31081694 : ℕ) = ((1133104399 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 15540847) (v := 1454639756) (w := 1133104399) power15540847 (by decide)
private theorem power62163389 : (6 : ZMod 2983842709) ^ (62163389 : ℕ) = ((323814741 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 31081694) (v := 1133104399) (w := 323814741) power31081694 (by decide)
private theorem power124326779 : (6 : ZMod 2983842709) ^ (124326779 : ℕ) = ((123054954 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 62163389) (v := 323814741) (w := 123054954) power62163389 (by decide)
private theorem power248653559 : (6 : ZMod 2983842709) ^ (248653559 : ℕ) = ((2126659590 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 124326779) (v := 123054954) (w := 2126659590) power124326779 (by decide)
private theorem power497307118 : (6 : ZMod 2983842709) ^ (497307118 : ℕ) = ((2086116906 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 248653559) (v := 2126659590) (w := 2086116906) power248653559 (by decide)
private theorem power994614236 : (6 : ZMod 2983842709) ^ (994614236 : ℕ) = ((2086116905 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 497307118) (v := 2086116906) (w := 2086116905) power497307118 (by decide)
private theorem power6 : (6 : ZMod 2983842709) ^ (6 : ℕ) = ((46656 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 3) (v := 216) (w := 46656) power3 (by decide)
private theorem power12 : (6 : ZMod 2983842709) ^ (12 : ℕ) = ((2176782336 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 6) (v := 46656) (w := 2176782336) power6 (by decide)
private theorem power25 : (6 : ZMod 2983842709) ^ (25 : ℕ) = ((1445582272 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 12) (v := 2176782336) (w := 1445582272) power12 (by decide)
private theorem power50 : (6 : ZMod 2983842709) ^ (50 : ℕ) = ((2334662824 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 25) (v := 1445582272) (w := 2334662824) power25 (by decide)
private theorem power101 : (6 : ZMod 2983842709) ^ (101 : ℕ) = ((2054557270 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 50) (v := 2334662824) (w := 2054557270) power50 (by decide)
private theorem power203 : (6 : ZMod 2983842709) ^ (203 : ℕ) = ((204140563 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 101) (v := 2054557270) (w := 204140563) power101 (by decide)
private theorem power406 : (6 : ZMod 2983842709) ^ (406 : ℕ) = ((1713856491 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 203) (v := 204140563) (w := 1713856491) power203 (by decide)
private theorem power813 : (6 : ZMod 2983842709) ^ (813 : ℕ) = ((2451571424 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 406) (v := 1713856491) (w := 2451571424) power406 (by decide)
private theorem power1626 : (6 : ZMod 2983842709) ^ (1626 : ℕ) = ((586216511 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 813) (v := 2451571424) (w := 586216511) power813 (by decide)
private theorem power3252 : (6 : ZMod 2983842709) ^ (3252 : ℕ) = ((398828813 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 1626) (v := 586216511) (w := 398828813) power1626 (by decide)
private theorem power6504 : (6 : ZMod 2983842709) ^ (6504 : ℕ) = ((1335003040 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 3252) (v := 398828813) (w := 1335003040) power3252 (by decide)
private theorem power13008 : (6 : ZMod 2983842709) ^ (13008 : ℕ) = ((361069163 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 6504) (v := 1335003040) (w := 361069163) power6504 (by decide)
private theorem power26017 : (6 : ZMod 2983842709) ^ (26017 : ℕ) = ((711176103 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 13008) (v := 361069163) (w := 711176103) power13008 (by decide)
private theorem power52034 : (6 : ZMod 2983842709) ^ (52034 : ℕ) = ((1043668517 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 26017) (v := 711176103) (w := 1043668517) power26017 (by decide)
private theorem power104068 : (6 : ZMod 2983842709) ^ (104068 : ℕ) = ((1172898742 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 52034) (v := 1043668517) (w := 1172898742) power52034 (by decide)
private theorem power208136 : (6 : ZMod 2983842709) ^ (208136 : ℕ) = ((1058546083 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 104068) (v := 1172898742) (w := 1058546083) power104068 (by decide)
private theorem power416272 : (6 : ZMod 2983842709) ^ (416272 : ℕ) = ((1008513063 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 208136) (v := 1058546083) (w := 1008513063) power208136 (by decide)
private theorem power832545 : (6 : ZMod 2983842709) ^ (832545 : ℕ) = ((542091580 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 416272) (v := 1008513063) (w := 542091580) power416272 (by decide)
private theorem power1665090 : (6 : ZMod 2983842709) ^ (1665090 : ℕ) = ((374336713 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 832545) (v := 542091580) (w := 374336713) power832545 (by decide)
private theorem power3330181 : (6 : ZMod 2983842709) ^ (3330181 : ℕ) = ((2859656788 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 1665090) (v := 374336713) (w := 2859656788) power1665090 (by decide)
private theorem power6660363 : (6 : ZMod 2983842709) ^ (6660363 : ℕ) = ((1526884201 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 3330181) (v := 2859656788) (w := 1526884201) power3330181 (by decide)
private theorem power13320726 : (6 : ZMod 2983842709) ^ (13320726 : ℕ) = ((95297728 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 6660363) (v := 1526884201) (w := 95297728) power6660363 (by decide)
private theorem power26641452 : (6 : ZMod 2983842709) ^ (26641452 : ℕ) = ((470579785 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 13320726) (v := 95297728) (w := 470579785) power13320726 (by decide)
private theorem power53282905 : (6 : ZMod 2983842709) ^ (53282905 : ℕ) = ((2446359758 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 26641452) (v := 470579785) (w := 2446359758) power26641452 (by decide)
private theorem power106565811 : (6 : ZMod 2983842709) ^ (106565811 : ℕ) = ((1081270975 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 53282905) (v := 2446359758) (w := 1081270975) power53282905 (by decide)
private theorem power213131622 : (6 : ZMod 2983842709) ^ (213131622 : ℕ) = ((820547927 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 106565811) (v := 1081270975) (w := 820547927) power106565811 (by decide)
private theorem power426263244 : (6 : ZMod 2983842709) ^ (426263244 : ℕ) = ((23674534 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 213131622) (v := 820547927) (w := 23674534) power213131622 (by decide)
private theorem power4 : (6 : ZMod 2983842709) ^ (4 : ℕ) = ((1296 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 2) (v := 36) (w := 1296) power2 (by decide)
private theorem power8 : (6 : ZMod 2983842709) ^ (8 : ℕ) = ((1679616 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 4) (v := 1296) (w := 1679616) power4 (by decide)
private theorem power16 : (6 : ZMod 2983842709) ^ (16 : ℕ) = ((1378547451 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 8) (v := 1679616) (w := 1378547451) power8 (by decide)
private theorem power32 : (6 : ZMod 2983842709) ^ (32 : ℕ) = ((1770700012 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 16) (v := 1378547451) (w := 1770700012) power16 (by decide)
private theorem power64 : (6 : ZMod 2983842709) ^ (64 : ℕ) = ((1936431713 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 32) (v := 1770700012) (w := 1936431713) power32 (by decide)
private theorem power129 : (6 : ZMod 2983842709) ^ (129 : ℕ) = ((571409341 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 64) (v := 1936431713) (w := 571409341) power64 (by decide)
private theorem power258 : (6 : ZMod 2983842709) ^ (258 : ℕ) = ((2452396622 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 129) (v := 571409341) (w := 2452396622) power129 (by decide)
private theorem power517 : (6 : ZMod 2983842709) ^ (517 : ℕ) = ((241608670 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 258) (v := 2452396622) (w := 241608670) power258 (by decide)
private theorem power1034 : (6 : ZMod 2983842709) ^ (1034 : ℕ) = ((2423578574 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 517) (v := 241608670) (w := 2423578574) power517 (by decide)
private theorem power2069 : (6 : ZMod 2983842709) ^ (2069 : ℕ) = ((2474378518 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 1034) (v := 2423578574) (w := 2474378518) power1034 (by decide)
private theorem power4139 : (6 : ZMod 2983842709) ^ (4139 : ℕ) = ((791097709 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 2069) (v := 2474378518) (w := 791097709) power2069 (by decide)
private theorem power8278 : (6 : ZMod 2983842709) ^ (8278 : ℕ) = ((2296022070 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 4139) (v := 791097709) (w := 2296022070) power4139 (by decide)
private theorem power16556 : (6 : ZMod 2983842709) ^ (16556 : ℕ) = ((491235067 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 8278) (v := 2296022070) (w := 491235067) power8278 (by decide)
private theorem power33112 : (6 : ZMod 2983842709) ^ (33112 : ℕ) = ((367359458 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 16556) (v := 491235067) (w := 367359458) power16556 (by decide)
private theorem power66225 : (6 : ZMod 2983842709) ^ (66225 : ℕ) = ((2359945317 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 33112) (v := 367359458) (w := 2359945317) power33112 (by decide)
private theorem power132450 : (6 : ZMod 2983842709) ^ (132450 : ℕ) = ((2070361855 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 66225) (v := 2359945317) (w := 2070361855) power66225 (by decide)
private theorem power264900 : (6 : ZMod 2983842709) ^ (264900 : ℕ) = ((830025193 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 132450) (v := 2070361855) (w := 830025193) power132450 (by decide)
private theorem power529801 : (6 : ZMod 2983842709) ^ (529801 : ℕ) = ((1850071765 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 264900) (v := 830025193) (w := 1850071765) power264900 (by decide)
private theorem power1059603 : (6 : ZMod 2983842709) ^ (1059603 : ℕ) = ((1767947143 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 529801) (v := 1850071765) (w := 1767947143) power529801 (by decide)
private theorem power2119206 : (6 : ZMod 2983842709) ^ (2119206 : ℕ) = ((1737319461 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 1059603) (v := 1767947143) (w := 1737319461) power1059603 (by decide)
private theorem power4238412 : (6 : ZMod 2983842709) ^ (4238412 : ℕ) = ((87459511 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 2119206) (v := 1737319461) (w := 87459511) power2119206 (by decide)
private theorem power8476825 : (6 : ZMod 2983842709) ^ (8476825 : ℕ) = ((1441922487 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 4238412) (v := 87459511) (w := 1441922487) power4238412 (by decide)
private theorem power16953651 : (6 : ZMod 2983842709) ^ (16953651 : ℕ) = ((1229408169 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 8476825) (v := 1441922487) (w := 1229408169) power8476825 (by decide)
private theorem power33907303 : (6 : ZMod 2983842709) ^ (33907303 : ℕ) = ((733116331 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 16953651) (v := 1229408169) (w := 733116331) power16953651 (by decide)
private theorem power67814607 : (6 : ZMod 2983842709) ^ (67814607 : ℕ) = ((792393304 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 33907303) (v := 733116331) (w := 792393304) power33907303 (by decide)
private theorem power135629214 : (6 : ZMod 2983842709) ^ (135629214 : ℕ) = ((409695183 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 67814607) (v := 792393304) (w := 409695183) power67814607 (by decide)
private theorem power271258428 : (6 : ZMod 2983842709) ^ (271258428 : ℕ) = ((274071272 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 135629214) (v := 409695183) (w := 274071272) power135629214 (by decide)
private theorem power28 : (6 : ZMod 2983842709) ^ (28 : ℕ) = ((1926129016 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 14) (v := 784253662) (w := 1926129016) power14 (by decide)
private theorem power57 : (6 : ZMod 2983842709) ^ (57 : ℕ) = ((2119904285 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 28) (v := 1926129016) (w := 2119904285) power28 (by decide)
private theorem power115 : (6 : ZMod 2983842709) ^ (115 : ℕ) = ((1799694537 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 57) (v := 2119904285) (w := 1799694537) power57 (by decide)
private theorem power231 : (6 : ZMod 2983842709) ^ (231 : ℕ) = ((2839772766 : ℕ) : ZMod 2983842709) :=
  squareMulPower (e := 115) (v := 1799694537) (w := 2839772766) power115 (by decide)
private theorem power462 : (6 : ZMod 2983842709) ^ (462 : ℕ) = ((1500531629 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 231) (v := 2839772766) (w := 1500531629) power231 (by decide)
private theorem power924 : (6 : ZMod 2983842709) ^ (924 : ℕ) = ((2508899568 : ℕ) : ZMod 2983842709) :=
  squarePower (e := 462) (v := 1500531629) (w := 2508899568) power462 (by decide)

private theorem large_factor : (3229267 : ℕ).Prime := by
  have root : (3229267 : ℕ).sqrt = 1797 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have checks : ((List.range 1798).all fun d => if d < 2 then true else decide (3229267 % d ≠ 0)) = true := by
    decide +kernel
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, fun d hd hroot dvd => ?_⟩
  rw [root] at hroot
  have check := List.all_eq_true.mp checks d (List.mem_range.mpr (Nat.lt_succ_of_le hroot))
  simp only [if_neg (Nat.not_lt.mpr hd), decide_eq_true_eq] at check
  exact check (Nat.dvd_iff_mod_eq_zero.mp dvd)

private theorem prime_divisor {q : ℕ} (prime : q.Prime) (divides : q ∣ 2983842708) :
    q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 11 ∨ q = 3229267 := by
  have d : q ∣ 2 * (2 * (3 * (7 * (11 * 3229267)))) := divides
  rcases prime.dvd_mul.mp d with factor | d
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp factor)
  rcases prime.dvd_mul.mp d with factor | d
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp factor)
  rcases prime.dvd_mul.mp d with factor | d
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp factor))
  rcases prime.dvd_mul.mp d with factor | d
  · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp factor)))
  rcases prime.dvd_mul.mp d with factor | d
  · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp factor))))
  exact Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq prime large_factor).mp d))))

theorem terminal_prime : (2983842709 : ℕ).Prime := by
  apply lucas_primality 2983842709 (6 : ZMod 2983842709)
  · exact power2983842708
  · intro q prime divides
    rcases prime_divisor prime divides with rfl | rfl | rfl | rfl | rfl
    · change (6 : ZMod 2983842709) ^ (1491921354 : ℕ) ≠ 1
      rw [power1491921354]
      decide
    · change (6 : ZMod 2983842709) ^ (994614236 : ℕ) ≠ 1
      rw [power994614236]
      decide
    · change (6 : ZMod 2983842709) ^ (426263244 : ℕ) ≠ 1
      rw [power426263244]
      decide
    · change (6 : ZMod 2983842709) ^ (271258428 : ℕ) ≠ 1
      rw [power271258428]
      decide
    · change (6 : ZMod 2983842709) ^ (924 : ℕ) ≠ 1
      rw [power924]
      decide

#print axioms terminal_prime

end OMA.S_mo_212985.SixthPrimality
