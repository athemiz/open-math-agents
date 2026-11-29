import SixthRoughLevels


set_option maxRecDepth 160000
set_option maxHeartbeats 0

namespace OMA.S_mo_212985.SixthRough

open RoughRecursion FifthRough

private theorem branch0 : q0 271258428 = 8409272435614498 := by fourth_kernel_rfl
private theorem branch1 : q1 229526362 = 5473491110982327 := by fourth_kernel_rfl
private theorem branch2 : q2 175520159 = 2954548886618101 := by fourth_kernel_rfl
private theorem branch3 : q3 157044353 = 2226142188348494 := by fourth_kernel_rfl
private theorem branch4 : q4 129732291 = 1439206819045966 := by fourth_kernel_rfl
private theorem branch5 : q5 102891127 = 865919816480042 := by fourth_kernel_rfl
private theorem branch6 : q6 96252990 = 731660908266030 := by fourth_kernel_rfl
private theorem branch7 : q7 80644397 = 497038081305925 := by fourth_kernel_rfl
private theorem branch8 : q8 72776651 = 393846256577752 := by fourth_kernel_rfl
private theorem branch9 : q9 69391690 = 349329676286386 := by fourth_kernel_rfl
private theorem branch10 : q10 63486015 = 285602120408203 := by fourth_kernel_rfl
private theorem branch11 : q11 56298919 = 219821007325986 := by fourth_kernel_rfl
private theorem branch12 : q12 50573605 = 174038352726811 := by fourth_kernel_rfl
private theorem branch13 : q13 48915454 = 160052491823206 := by fourth_kernel_rfl
private theorem branch14 : q14 44534965 = 130492528058805 := by fourth_kernel_rfl
private theorem branch15 : q15 42025953 = 114465837479651 := by fourth_kernel_rfl
private theorem branch16 : q16 40874557 = 106749063470137 := by fourth_kernel_rfl
private theorem branch17 : q17 37770160 = 89893478084167 := by fourth_kernel_rfl
private theorem branch18 : q18 35949912 = 80399633596720 := by fourth_kernel_rfl
private theorem branch19 : q19 33526322 = 69076448031325 := by fourth_kernel_rfl
private theorem branch20 : q20 30761265 = 57493118055238 := by fourth_kernel_rfl
private theorem branch21 : q21 29542997 = 52478010669789 := by fourth_kernel_rfl
private theorem branch22 : q22 28969346 = 49957830626715 := by fourth_kernel_rfl
private theorem branch23 : q23 27886380 = 45841196237661 := by fourth_kernel_rfl
private theorem branch24 : q24 27374703 = 43761283316200 := by fourth_kernel_rfl
private theorem branch25 : q25 26405687 = 40344837292225 := by fourth_kernel_rfl
private theorem branch26 : q26 23494824 = 31659644610427 := by fourth_kernel_rfl
private theorem branch27 : q27 22777425 = 29524443399173 := by fourth_kernel_rfl

theorem part00 (s0 : q0 2983842709 = 1017521979628565447) :
    q28 2983842709 = 503050573370863083 := by
  have s1 : q1 2983842709 = 925019982836806156 := by
    have rhs : q0 (2983842709 / 11) = 8409272435614498 := branch0
    simpa only [q1, if_neg (by decide : ¬ 2983842709 < 121), s0, rhs] using
      (show (1017521979628565447 : ℕ) - 11 * (8409272435614498 - 17) = 925019982836806156 by decide)
  have s2 : q2 2983842709 = 853864598394036269 := by
    have rhs : q1 (2983842709 / 13) = 5473491110982327 := branch1
    simpa only [q2, if_neg (by decide : ¬ 2983842709 < 169), s1, rhs] using
      (show (925019982836806156 : ℕ) - 13 * (5473491110982327 - 28) = 853864598394036269 by decide)
  have s3 : q3 2983842709 = 803637267321529249 := by
    have rhs : q2 (2983842709 / 17) = 2954548886618101 := branch2
    simpa only [q3, if_neg (by decide : ¬ 2983842709 < 289), s2, rhs] using
      (show (853864598394036269 : ℕ) - 17 * (2954548886618101 - 41) = 803637267321529249 by decide)
  have s4 : q4 2983842709 = 761340565742908965 := by
    have rhs : q3 (2983842709 / 19) = 2226142188348494 := branch3
    simpa only [q4, if_neg (by decide : ¬ 2983842709 < 361), s3, rhs] using
      (show (803637267321529249 : ℕ) - 19 * (2226142188348494 - 58) = 761340565742908965 by decide)
  have s5 : q5 2983842709 = 728238808904853518 := by
    have rhs : q4 (2983842709 / 23) = 1439206819045966 := branch4
    simpa only [q5, if_neg (by decide : ¬ 2983842709 < 529), s4, rhs] using
      (show (761340565742908965 : ℕ) - 23 * (1439206819045966 - 77) = 728238808904853518 by decide)
  have s6 : q6 2983842709 = 703127134226935200 := by
    have rhs : q5 (2983842709 / 29) = 865919816480042 := branch5
    simpa only [q6, if_neg (by decide : ¬ 2983842709 < 841), s5, rhs] using
      (show (728238808904853518 : ℕ) - 29 * (865919816480042 - 100) = 703127134226935200 by decide)
  have s7 : q7 2983842709 = 680445646070692269 := by
    have rhs : q6 (2983842709 / 31) = 731660908266030 := branch6
    simpa only [q7, if_neg (by decide : ¬ 2983842709 < 961), s6, rhs] using
      (show (703127134226935200 : ℕ) - 31 * (731660908266030 - 129) = 680445646070692269 by decide)
  have s8 : q8 2983842709 = 662055237062378964 := by
    have rhs : q7 (2983842709 / 37) = 497038081305925 := branch7
    simpa only [q8, if_neg (by decide : ¬ 2983842709 < 1369), s7, rhs] using
      (show (680445646070692269 : ℕ) - 37 * (497038081305925 - 160) = 662055237062378964 by decide)
  have s9 : q9 2983842709 = 645907540542699209 := by
    have rhs : q8 (2983842709 / 41) = 393846256577752 := branch8
    simpa only [q9, if_neg (by decide : ¬ 2983842709 < 1681), s8, rhs] using
      (show (662055237062378964 : ℕ) - 41 * (393846256577752 - 197) = 645907540542699209 by decide)
  have s10 : q10 2983842709 = 630886364462394845 := by
    have rhs : q9 (2983842709 / 43) = 349329676286386 := branch9
    simpa only [q10, if_neg (by decide : ¬ 2983842709 < 1849), s9, rhs] using
      (show (645907540542699209 : ℕ) - 43 * (349329676286386 - 238) = 630886364462394845 by decide)
  have s11 : q11 2983842709 = 617463064803222511 := by
    have rhs : q10 (2983842709 / 47) = 285602120408203 := branch10
    simpa only [q11, if_neg (by decide : ¬ 2983842709 < 2209), s10, rhs] using
      (show (630886364462394845 : ℕ) - 47 * (285602120408203 - 281) = 617463064803222511 by decide)
  have s12 : q12 2983842709 = 605812551414962637 := by
    have rhs : q11 (2983842709 / 53) = 219821007325986 := branch11
    simpa only [q12, if_neg (by decide : ¬ 2983842709 < 2809), s11, rhs] using
      (show (617463064803222511 : ℕ) - 53 * (219821007325986 - 328) = 605812551414962637 by decide)
  have s13 : q13 2983842709 = 595544288604103267 := by
    have rhs : q12 (2983842709 / 59) = 174038352726811 := branch12
    simpa only [q13, if_neg (by decide : ¬ 2983842709 < 3481), s12, rhs] using
      (show (605812551414962637 : ℕ) - 59 * (174038352726811 - 381) = 595544288604103267 by decide)
  have s14 : q14 2983842709 = 585781086602914541 := by
    have rhs : q13 (2983842709 / 61) = 160052491823206 := branch13
    simpa only [q14, if_neg (by decide : ¬ 2983842709 < 3721), s13, rhs] using
      (show (595544288604103267 : ℕ) - 61 * (160052491823206 - 440) = 585781086602914541 by decide)
  have s15 : q15 2983842709 = 577038087223008173 := by
    have rhs : q14 (2983842709 / 67) = 130492528058805 := branch14
    simpa only [q15, if_neg (by decide : ¬ 2983842709 < 4489), s14, rhs] using
      (show (585781086602914541 : ℕ) - 67 * (130492528058805 - 501) = 577038087223008173 by decide)
  have s16 : q16 2983842709 = 568911012761993280 := by
    have rhs : q15 (2983842709 / 71) = 114465837479651 := branch15
    simpa only [q16, if_neg (by decide : ¬ 2983842709 < 5041), s15, rhs] using
      (show (577038087223008173 : ℕ) - 71 * (114465837479651 - 568) = 568911012761993280 by decide)
  have s17 : q17 2983842709 = 561118331128719926 := by
    have rhs : q16 (2983842709 / 73) = 106749063470137 := branch16
    simpa only [q17, if_neg (by decide : ¬ 2983842709 < 5329), s16, rhs] using
      (show (568911012761993280 : ℕ) - 73 * (106749063470137 - 639) = 561118331128719926 by decide)
  have s18 : q18 2983842709 = 554016746360126981 := by
    have rhs : q17 (2983842709 / 79) = 89893478084167 := branch17
    simpa only [q18, if_neg (by decide : ¬ 2983842709 < 6241), s17, rhs] using
      (show (561118331128719926 : ℕ) - 79 * (89893478084167 - 712) = 554016746360126981 by decide)
  have s19 : q19 2983842709 = 547343576771664874 := by
    have rhs : q18 (2983842709 / 83) = 80399633596720 := branch18
    simpa only [q19, if_neg (by decide : ¬ 2983842709 < 6889), s18, rhs] using
      (show (554016746360126981 : ℕ) - 83 * (80399633596720 - 791) = 547343576771664874 by decide)
  have s20 : q20 2983842709 = 541195772896954735 := by
    have rhs : q19 (2983842709 / 89) = 69076448031325 := branch19
    simpa only [q20, if_neg (by decide : ¬ 2983842709 < 7921), s19, rhs] using
      (show (547343576771664874 : ℕ) - 89 * (69076448031325 - 874) = 541195772896954735 by decide)
  have s21 : q21 2983842709 = 535618940445690060 := by
    have rhs : q20 (2983842709 / 97) = 57493118055238 := branch20
    simpa only [q21, if_neg (by decide : ¬ 2983842709 < 9409), s20, rhs] using
      (show (541195772896954735 : ℕ) - 97 * (57493118055238 - 963) = 535618940445690060 by decide)
  have s22 : q22 2983842709 = 530318661368148431 := by
    have rhs : q21 (2983842709 / 101) = 52478010669789 := branch21
    simpa only [q22, if_neg (by decide : ¬ 2983842709 < 10201), s21, rhs] using
      (show (535618940445690060 : ℕ) - 101 * (52478010669789 - 1060) = 530318661368148431 by decide)
  have s23 : q23 2983842709 = 525173004813716369 := by
    have rhs : q22 (2983842709 / 103) = 49957830626715 := branch22
    simpa only [q23, if_neg (by decide : ¬ 2983842709 < 10609), s22, rhs] using
      (show (530318661368148431 : ℕ) - 103 * (49957830626715 - 1161) = 525173004813716369 by decide)
  have s24 : q24 2983842709 = 520267996816421890 := by
    have rhs : q23 (2983842709 / 107) = 45841196237661 := branch23
    simpa only [q24, if_neg (by decide : ¬ 2983842709 < 11449), s23, rhs] using
      (show (525173004813716369 : ℕ) - 107 * (45841196237661 - 1264) = 520267996816421890 by decide)
  have s25 : q25 2983842709 = 515498016935105529 := by
    have rhs : q24 (2983842709 / 109) = 43761283316200 := branch24
    simpa only [q25, if_neg (by decide : ¬ 2983842709 < 11881), s24, rhs] using
      (show (520267996816421890 : ℕ) - 109 * (43761283316200 - 1371) = 515498016935105529 by decide)
  have s26 : q26 2983842709 = 510939050321251344 := by
    have rhs : q25 (2983842709 / 113) = 40344837292225 := branch25
    simpa only [q26, if_neg (by decide : ¬ 2983842709 < 12769), s25, rhs] using
      (show (515498016935105529 : ℕ) - 113 * (40344837292225 - 1480) = 510939050321251344 by decide)
  have s27 : q27 2983842709 = 506918275455929426 := by
    have rhs : q26 (2983842709 / 127) = 31659644610427 := branch26
    simpa only [q27, if_neg (by decide : ¬ 2983842709 < 16129), s26, rhs] using
      (show (510939050321251344 : ℕ) - 127 * (31659644610427 - 1593) = 506918275455929426 by decide)
  have s28 : q28 2983842709 = 503050573370863083 := by
    have rhs : q27 (2983842709 / 131) = 29524443399173 := branch27
    simpa only [q28, if_neg (by decide : ¬ 2983842709 < 17161), s27, rhs] using
      (show (506918275455929426 : ℕ) - 131 * (29524443399173 - 1720) = 503050573370863083 by decide)
  exact s28

#print axioms part00

end OMA.S_mo_212985.SixthRough


set_option maxRecDepth 160000
set_option maxHeartbeats 0

namespace OMA.S_mo_212985.SixthRough

open RoughRecursion FifthRough

private theorem branch28 : q28 21779873 = 26792457146342 := by fourth_kernel_rfl
private theorem branch29 : q29 21466494 = 25840892069519 := by fourth_kernel_rfl
private theorem branch30 : q30 20025789 = 22332602988725 := by fourth_kernel_rfl
private theorem branch31 : q31 19760547 = 21603289452052 := by fourth_kernel_rfl
private theorem branch32 : q32 19005367 = 19856974490957 := by fourth_kernel_rfl
private theorem branch33 : q33 18305783 = 18311220206564 := by fourth_kernel_rfl
private theorem branch34 : q34 17867321 = 17342788605922 := by fourth_kernel_rfl
private theorem branch35 : q35 17247645 = 16070095639944 := by fourth_kernel_rfl
private theorem branch36 : q36 16669512 = 14929337794156 := by fourth_kernel_rfl
private theorem branch37 : q37 16485318 = 14525302973843 := by fourth_kernel_rfl
private theorem branch38 : q38 15622213 = 12978609023837 := by fourth_kernel_rfl
private theorem branch39 : q39 15460324 = 12649094792527 := by fourth_kernel_rfl
private theorem branch40 : q40 15146409 = 12083504638156 := by fourth_kernel_rfl
private theorem branch41 : q41 14994184 = 11786830406099 := by fourth_kernel_rfl
private theorem branch42 : q42 14141434 = 10438124144805 := by fourth_kernel_rfl
private theorem branch43 : q43 13380460 = 9306422967516 := by fourth_kernel_rfl
private theorem branch44 : q44 13144681 = 8944615902779 := by fourth_kernel_rfl
private theorem branch45 : q45 13029880 = 8752944309718 := by fourth_kernel_rfl
private theorem branch46 : q46 12806191 = 8421666207449 := by fourth_kernel_rfl
private theorem branch47 : q47 12484697 = 7973193547624 := by fourth_kernel_rfl
private theorem branch48 : q48 12381090 = 7810463302500 := by fourth_kernel_rfl
private theorem branch49 : q49 11887819 = 7173055753047 := by fourth_kernel_rfl
private theorem branch50 : q50 11610282 = 6816093891778 := by fourth_kernel_rfl
private theorem branch51 : q51 11345409 = 6484095547138 := by fourth_kernel_rfl
private theorem branch52 : q52 11092352 = 6175459661058 := by fourth_kernel_rfl
private theorem branch53 : q53 11010489 = 6062328476028 := by fourth_kernel_rfl
private theorem branch54 : q54 10771995 = 5781280047045 := by fourth_kernel_rfl
private theorem branch55 : q55 10618657 = 5597568835217 := by fourth_kernel_rfl

theorem part01 (s28 : q28 2983842709 = 503050573370863083) :
    q56 2983842709 = 436673468452806080 := by
  have s29 : q29 2983842709 = 499380006742067816 := by
    have rhs : q28 (2983842709 / 137) = 26792457146342 := branch28
    simpa only [q29, if_neg (by decide : ¬ 2983842709 < 18769), s28, rhs] using
      (show (503050573370863083 : ℕ) - 137 * (26792457146342 - 1851) = 499380006742067816 by decide)
  have s30 : q30 2983842709 = 495788122744681007 := by
    have rhs : q29 (2983842709 / 139) = 25840892069519 := branch29
    simpa only [q30, if_neg (by decide : ¬ 2983842709 < 19321), s29, rhs] using
      (show (499380006742067816 : ℕ) - 139 * (25840892069519 - 1988) = 495788122744681007 by decide)
  have s31 : q31 2983842709 = 492460564899677905 := by
    have rhs : q30 (2983842709 / 149) = 22332602988725 := branch30
    simpa only [q31, if_neg (by decide : ¬ 2983842709 < 22201), s30, rhs] using
      (show (495788122744681007 : ℕ) - 149 * (22332602988725 - 2127) = 492460564899677905 by decide)
  have s32 : q32 2983842709 = 489198468192761729 := by
    have rhs : q31 (2983842709 / 151) = 21603289452052 := branch31
    simpa only [q32, if_neg (by decide : ¬ 2983842709 < 22801), s31, rhs] using
      (show (492460564899677905 : ℕ) - 151 * (21603289452052 - 2276) = 489198468192761729 by decide)
  have s33 : q33 2983842709 = 486080923198062519 := by
    have rhs : q32 (2983842709 / 157) = 19856974490957 := branch32
    simpa only [q33, if_neg (by decide : ¬ 2983842709 < 24649), s32, rhs] using
      (show (489198468192761729 : ℕ) - 157 * (19856974490957 - 2427) = 486080923198062519 by decide)
  have s34 : q34 2983842709 = 483096194304813779 := by
    have rhs : q33 (2983842709 / 163) = 18311220206564 := branch33
    simpa only [q34, if_neg (by decide : ¬ 2983842709 < 26569), s33, rhs] using
      (show (486080923198062519 : ℕ) - 163 * (18311220206564 - 2584) = 483096194304813779 by decide)
  have s35 : q35 2983842709 = 480199948608083554 := by
    have rhs : q34 (2983842709 / 167) = 17342788605922 := branch34
    simpa only [q35, if_neg (by decide : ¬ 2983842709 < 27889), s34, rhs] using
      (show (483096194304813779 : ℕ) - 167 * (17342788605922 - 2747) = 480199948608083554 by decide)
  have s36 : q36 2983842709 = 477419822062877364 := by
    have rhs : q35 (2983842709 / 173) = 16070095639944 := branch35
    simpa only [q36, if_neg (by decide : ¬ 2983842709 < 29929), s35, rhs] using
      (show (480199948608083554 : ℕ) - 173 * (16070095639944 - 2914) = 477419822062877364 by decide)
  have s37 : q37 2983842709 = 474747470598276013 := by
    have rhs : q36 (2983842709 / 179) = 14929337794156 := branch36
    simpa only [q37, if_neg (by decide : ¬ 2983842709 < 32041), s36, rhs] using
      (show (477419822062877364 : ℕ) - 179 * (14929337794156 - 3087) = 474747470598276013 by decide)
  have s38 : q38 2983842709 = 472118390760601576 := by
    have rhs : q37 (2983842709 / 181) = 14525302973843 := branch37
    simpa only [q38, if_neg (by decide : ¬ 2983842709 < 32761), s37, rhs] using
      (show (474747470598276013 : ℕ) - 181 * (14525302973843 - 3266) = 472118390760601576 by decide)
  have s39 : q39 2983842709 = 469639476437707086 := by
    have rhs : q38 (2983842709 / 191) = 12978609023837 := branch38
    simpa only [q39, if_neg (by decide : ¬ 2983842709 < 36481), s38, rhs] using
      (show (472118390760601576 : ℕ) - 191 * (12978609023837 - 3447) = 469639476437707086 by decide)
  have s40 : q40 2983842709 = 467198201143451509 := by
    have rhs : q39 (2983842709 / 193) = 12649094792527 := branch39
    simpa only [q40, if_neg (by decide : ¬ 2983842709 < 37249), s39, rhs] using
      (show (469639476437707086 : ℕ) - 193 * (12649094792527 - 3638) = 467198201143451509 by decide)
  have s41 : q41 2983842709 = 464817750730489484 := by
    have rhs : q40 (2983842709 / 197) = 12083504638156 := branch40
    simpa only [q41, if_neg (by decide : ¬ 2983842709 < 38809), s40, rhs] using
      (show (467198201143451509 : ℕ) - 197 * (12083504638156 - 3831) = 464817750730489484 by decide)
  have s42 : q42 2983842709 = 462472171480477355 := by
    have rhs : q41 (2983842709 / 199) = 11786830406099 := branch41
    simpa only [q42, if_neg (by decide : ¬ 2983842709 < 39601), s41, rhs] using
      (show (464817750730489484 : ℕ) - 199 * (11786830406099 - 4028) = 462472171480477355 by decide)
  have s43 : q43 2983842709 = 460269727286815397 := by
    have rhs : q42 (2983842709 / 211) = 10438124144805 := branch42
    simpa only [q43, if_neg (by decide : ¬ 2983842709 < 44521), s42, rhs] using
      (show (462472171480477355 : ℕ) - 211 * (10438124144805 - 4227) = 460269727286815397 by decide)
  have s44 : q44 2983842709 = 458194394966049003 := by
    have rhs : q43 (2983842709 / 223) = 9306422967516 := branch43
    simpa only [q44, if_neg (by decide : ¬ 2983842709 < 49729), s43, rhs] using
      (show (460269727286815397 : ℕ) - 223 * (9306422967516 - 4438) = 458194394966049003 by decide)
  have s45 : q45 2983842709 = 456163967157176217 := by
    have rhs : q44 (2983842709 / 227) = 8944615902779 := branch44
    simpa only [q45, if_neg (by decide : ¬ 2983842709 < 51529), s44, rhs] using
      (show (458194394966049003 : ℕ) - 227 * (8944615902779 - 4661) = 456163967157176217 by decide)
  have s46 : q46 2983842709 = 454159542911370147 := by
    have rhs : q45 (2983842709 / 229) = 8752944309718 := branch45
    simpa only [q46, if_neg (by decide : ¬ 2983842709 < 52441), s45, rhs] using
      (show (456163967157176217 : ℕ) - 229 * (8752944309718 - 4888) = 454159542911370147 by decide)
  have s47 : q47 2983842709 = 452197294686226791 := by
    have rhs : q46 (2983842709 / 233) = 8421666207449 := branch46
    simpa only [q47, if_neg (by decide : ¬ 2983842709 < 54289), s46, rhs] using
      (show (454159542911370147 : ℕ) - 233 * (8421666207449 - 5117) = 452197294686226791 by decide)
  have s48 : q48 2983842709 = 450291701429623305 := by
    have rhs : q47 (2983842709 / 239) = 7973193547624 := branch47
    simpa only [q48, if_neg (by decide : ¬ 2983842709 < 57121), s47, rhs] using
      (show (452197294686226791 : ℕ) - 239 * (7973193547624 - 5350) = 450291701429623305 by decide)
  have s49 : q49 2983842709 = 448409379775067754 := by
    have rhs : q48 (2983842709 / 241) = 7810463302500 := branch48
    simpa only [q49, if_neg (by decide : ¬ 2983842709 < 58081), s48, rhs] using
      (show (450291701429623305 : ℕ) - 241 * (7810463302500 - 5589) = 448409379775067754 by decide)
  have s50 : q50 2983842709 = 446608942782516287 := by
    have rhs : q49 (2983842709 / 251) = 7173055753047 := branch49
    simpa only [q50, if_neg (by decide : ¬ 2983842709 < 63001), s49, rhs] using
      (show (448409379775067754 : ℕ) - 251 * (7173055753047 - 5830) = 446608942782516287 by decide)
  have s51 : q51 2983842709 = 444857206653892158 := by
    have rhs : q50 (2983842709 / 257) = 6816093891778 := branch50
    simpa only [q51, if_neg (by decide : ¬ 2983842709 < 66049), s50, rhs] using
      (show (446608942782516287 : ℕ) - 257 * (6816093891778 - 6081) = 444857206653892158 by decide)
  have s52 : q52 2983842709 = 443151889526661758 := by
    have rhs : q51 (2983842709 / 263) = 6484095547138 := branch51
    simpa only [q52, if_neg (by decide : ¬ 2983842709 < 69169), s51, rhs] using
      (show (444857206653892158 : ℕ) - 263 * (6484095547138 - 6338) = 443151889526661758 by decide)
  have s53 : q53 2983842709 = 441490690879612825 := by
    have rhs : q52 (2983842709 / 269) = 6175459661058 := branch52
    simpa only [q53, if_neg (by decide : ¬ 2983842709 < 72361), s52, rhs] using
      (show (443151889526661758 : ℕ) - 269 * (6175459661058 - 6601) = 441490690879612825 by decide)
  have s54 : q54 2983842709 = 439847799864471007 := by
    have rhs : q53 (2983842709 / 271) = 6062328476028 := branch53
    simpa only [q54, if_neg (by decide : ¬ 2983842709 < 73441), s53, rhs] using
      (show (441490690879612825 : ℕ) - 271 * (6062328476028 - 6870) = 439847799864471007 by decide)
  have s55 : q55 2983842709 = 438246385293417599 := by
    have rhs : q54 (2983842709 / 277) = 5781280047045 := branch54
    simpa only [q55, if_neg (by decide : ¬ 2983842709 < 76729), s54, rhs] using
      (show (439847799864471007 : ℕ) - 277 * (5781280047045 - 7141) = 438246385293417599 by decide)
  have s56 : q56 2983842709 = 436673468452806080 := by
    have rhs : q55 (2983842709 / 281) = 5597568835217 := branch55
    simpa only [q56, if_neg (by decide : ¬ 2983842709 < 78961), s55, rhs] using
      (show (438246385293417599 : ℕ) - 281 * (5597568835217 - 7418) = 436673468452806080 by decide)
  exact s56

#print axioms part01

end OMA.S_mo_212985.SixthRough


set_option maxRecDepth 160000
set_option maxHeartbeats 0

namespace OMA.S_mo_212985.SixthRough

open RoughRecursion FifthRough

private theorem branch56 : q56 10543613 = 5499075956726 := by fourth_kernel_rfl
private theorem branch57 : q57 10183763 = 5111484355542 := by fourth_kernel_rfl
private theorem branch58 : q58 9719357 = 4639603225826 := by fourth_kernel_rfl
private theorem branch59 : q59 9594349 = 4505703496496 := by fourth_kernel_rfl
private theorem branch60 : q60 9533043 = 4433132404056 := by fourth_kernel_rfl
private theorem branch61 : q61 9412753 = 4307740697503 := by fourth_kernel_rfl
private theorem branch62 : q62 9014630 = 3937327265665 := by fourth_kernel_rfl
private theorem branch63 : q63 8854132 = 3785968692641 := by fourth_kernel_rfl
private theorem branch64 : q64 8598970 = 3559054776563 := by fourth_kernel_rfl
private theorem branch65 : q65 8549692 = 3507138797065 := by fourth_kernel_rfl
private theorem branch66 : q66 8452812 = 3417024662005 := by fourth_kernel_rfl
private theorem branch67 : q67 8311539 = 3293368645146 := by fourth_kernel_rfl
private theorem branch68 : q68 8130361 = 3141161958306 := by fourth_kernel_rfl
private theorem branch69 : q69 7999578 = 3031687520592 := by fourth_kernel_rfl
private theorem branch70 : q70 7872935 = 2927366596501 := by fourth_kernel_rfl
private theorem branch71 : q71 7790712 = 2857727270092 := by fourth_kernel_rfl
private theorem branch72 : q72 7670546 = 2761943764121 := by fourth_kernel_rfl
private theorem branch73 : q73 7515976 = 2643500734022 := by fourth_kernel_rfl
private theorem branch74 : q74 7441004 = 2583557552765 := by fourth_kernel_rfl
private theorem branch75 : q75 7295458 = 2475993535229 := by fourth_kernel_rfl
private theorem branch76 : q76 7121342 = 2352025735915 := by fourth_kernel_rfl
private theorem branch77 : q77 7087512 = 2323016024458 := by fourth_kernel_rfl
private theorem branch78 : q78 6923068 = 2209694932682 := by fourth_kernel_rfl
private theorem branch79 : q79 6891091 = 2183159965891 := by fourth_kernel_rfl
private theorem branch80 : q80 6796908 = 2117377610161 := by fourth_kernel_rfl
private theorem branch81 : q81 6735536 = 2073545260305 := by fourth_kernel_rfl
private theorem branch82 : q82 6645529 = 2012773768784 := by fourth_kernel_rfl
private theorem branch83 : q83 6529196 = 1937179119255 := by fourth_kernel_rfl

theorem part02 (s56 : q56 2983842709 = 436673468452806080) :
    q84 2983842709 = 404455697551714033 := by
  have s57 : q57 2983842709 = 435117229959231439 := by
    have rhs : q56 (2983842709 / 283) = 5499075956726 := branch56
    simpa only [q57, if_neg (by decide : ¬ 2983842709 < 80089), s56, rhs] using
      (show (436673468452806080 : ℕ) - 283 * (5499075956726 - 7699) = 435117229959231439 by decide)
  have s58 : q58 2983842709 = 433619565045396359 := by
    have rhs : q57 (2983842709 / 293) = 5111484355542 := branch57
    simpa only [q58, if_neg (by decide : ¬ 2983842709 < 85849), s57, rhs] using
      (show (435117229959231439 : ℕ) - 293 * (5111484355542 - 7982) = 433619565045396359 by decide)
  have s59 : q59 2983842709 = 432195206857608202 := by
    have rhs : q58 (2983842709 / 307) = 4639603225826 := branch58
    simpa only [q59, if_neg (by decide : ¬ 2983842709 < 94249), s58, rhs] using
      (show (433619565045396359 : ℕ) - 307 * (4639603225826 - 8275) = 432195206857608202 by decide)
  have s60 : q60 2983842709 = 430793933072866948 := by
    have rhs : q59 (2983842709 / 311) = 4505703496496 := branch59
    simpa only [q60, if_neg (by decide : ¬ 2983842709 < 96721), s59, rhs] using
      (show (432195206857608202 : ℕ) - 311 * (4505703496496 - 8582) = 430793933072866948 by decide)
  have s61 : q61 2983842709 = 429406362633180929 := by
    have rhs : q60 (2983842709 / 313) = 4433132404056 := branch60
    simpa only [q61, if_neg (by decide : ¬ 2983842709 < 97969), s60, rhs] using
      (show (430793933072866948 : ℕ) - 313 * (4433132404056 - 8893) = 429406362633180929 by decide)
  have s62 : q62 2983842709 = 428040808834990780 := by
    have rhs : q61 (2983842709 / 317) = 4307740697503 := branch61
    simpa only [q62, if_neg (by decide : ¬ 2983842709 < 100489), s61, rhs] using
      (show (429406362633180929 : ℕ) - 317 * (4307740697503 - 9206) = 428040808834990780 by decide)
  have s63 : q63 2983842709 = 426737553513207778 := by
    have rhs : q62 (2983842709 / 331) = 3937327265665 := branch62
    simpa only [q63, if_neg (by decide : ¬ 2983842709 < 109561), s62, rhs] using
      (show (428040808834990780 : ℕ) - 331 * (3937327265665 - 9523) = 426737553513207778 by decide)
  have s64 : q64 2983842709 = 425461682067108559 := by
    have rhs : q63 (2983842709 / 337) = 3785968692641 := branch63
    simpa only [q64, if_neg (by decide : ¬ 2983842709 < 113569), s63, rhs] using
      (show (426737553513207778 : ℕ) - 337 * (3785968692641 - 9854) = 425461682067108559 by decide)
  have s65 : q65 2983842709 = 424226690063177475 := by
    have rhs : q64 (2983842709 / 347) = 3559054776563 := branch64
    simpa only [q65, if_neg (by decide : ¬ 2983842709 < 120409), s64, rhs] using
      (show (425461682067108559 : ℕ) - 347 * (3559054776563 - 10191) = 424226690063177475 by decide)
  have s66 : q66 2983842709 = 423002698626679552 := by
    have rhs : q65 (2983842709 / 349) = 3507138797065 := branch65
    simpa only [q66, if_neg (by decide : ¬ 2983842709 < 121801), s65, rhs] using
      (show (424226690063177475 : ℕ) - 349 * (3507138797065 - 10538) = 423002698626679552 by decide)
  have s67 : q67 2983842709 = 421796488924834898 := by
    have rhs : q66 (2983842709 / 353) = 3417024662005 := branch66
    simpa only [q67, if_neg (by decide : ¬ 2983842709 < 124609), s66, rhs] using
      (show (423002698626679552 : ℕ) - 353 * (3417024662005 - 10887) = 421796488924834898 by decide)
  have s68 : q68 2983842709 = 420614169585262644 := by
    have rhs : q67 (2983842709 / 359) = 3293368645146 := branch67
    simpa only [q68, if_neg (by decide : ¬ 2983842709 < 128881), s67, rhs] using
      (show (421796488924834898 : ℕ) - 359 * (3293368645146 - 11240) = 420614169585262644 by decide)
  have s69 : q69 2983842709 = 419461363150821175 := by
    have rhs : q68 (2983842709 / 367) = 3141161958306 := branch68
    simpa only [q69, if_neg (by decide : ¬ 2983842709 < 134689), s68, rhs] using
      (show (420614169585262644 : ℕ) - 367 * (3141161958306 - 11599) = 419461363150821175 by decide)
  have s70 : q70 2983842709 = 418330543710103677 := by
    have rhs : q69 (2983842709 / 373) = 3031687520592 := branch69
    simpa only [q70, if_neg (by decide : ¬ 2983842709 < 139129), s69, rhs] using
      (show (419461363150821175 : ℕ) - 373 * (3031687520592 - 11966) = 418330543710103677 by decide)
  have s71 : q71 2983842709 = 417221071774706279 := by
    have rhs : q70 (2983842709 / 379) = 2927366596501 := branch70
    simpa only [q71, if_neg (by decide : ¬ 2983842709 < 143641), s70, rhs] using
      (show (418330543710103677 : ℕ) - 379 * (2927366596501 - 12339) = 417221071774706279 by decide)
  have s72 : q72 2983842709 = 416126562235132037 := by
    have rhs : q71 (2983842709 / 383) = 2857727270092 := branch71
    simpa only [q72, if_neg (by decide : ¬ 2983842709 < 146689), s71, rhs] using
      (show (417221071774706279 : ℕ) - 383 * (2857727270092 - 12718) = 416126562235132037 by decide)
  have s73 : q73 2983842709 = 415052166115985257 := by
    have rhs : q72 (2983842709 / 389) = 2761943764121 := branch72
    simpa only [q73, if_neg (by decide : ¬ 2983842709 < 151321), s72, rhs] using
      (show (416126562235132037 : ℕ) - 389 * (2761943764121 - 13101) = 415052166115985257 by decide)
  have s74 : q74 2983842709 = 414002696329934053 := by
    have rhs : q73 (2983842709 / 397) = 2643500734022 := branch73
    simpa only [q74, if_neg (by decide : ¬ 2983842709 < 157609), s73, rhs] using
      (show (415052166115985257 : ℕ) - 397 * (2643500734022 - 13490) = 414002696329934053 by decide)
  have s75 : q75 2983842709 = 412966689756843975 := by
    have rhs : q74 (2983842709 / 401) = 2583557552765 := branch74
    simpa only [q75, if_neg (by decide : ¬ 2983842709 < 160801), s74, rhs] using
      (show (414002696329934053 : ℕ) - 401 * (2583557552765 - 13887) = 412966689756843975 by decide)
  have s76 : q76 2983842709 = 411954008406779106 := by
    have rhs : q75 (2983842709 / 409) = 2475993535229 := branch75
    simpa only [q76, if_neg (by decide : ¬ 2983842709 < 167281), s75, rhs] using
      (show (412966689756843975 : ℕ) - 409 * (2475993535229 - 14288) = 411954008406779106 by decide)
  have s77 : q77 2983842709 = 410968509629588764 := by
    have rhs : q76 (2983842709 / 419) = 2352025735915 := branch76
    simpa only [q77, if_neg (by decide : ¬ 2983842709 < 175561), s76, rhs] using
      (show (411954008406779106 : ℕ) - 419 * (2352025735915 - 14697) = 410968509629588764 by decide)
  have s78 : q78 2983842709 = 409990519889655782 := by
    have rhs : q77 (2983842709 / 421) = 2323016024458 := branch77
    simpa only [q78, if_neg (by decide : ¬ 2983842709 < 177241), s77, rhs] using
      (show (410968509629588764 : ℕ) - 421 * (2323016024458 - 15116) = 409990519889655782 by decide)
  have s79 : q79 2983842709 = 409038141380366287 := by
    have rhs : q78 (2983842709 / 431) = 2209694932682 := branch78
    simpa only [q79, if_neg (by decide : ¬ 2983842709 < 185761), s78, rhs] using
      (show (409990519889655782 : ℕ) - 431 * (2209694932682 - 15537) = 409038141380366287 by decide)
  have s80 : q80 2983842709 = 408092833122049628 := by
    have rhs : q79 (2983842709 / 433) = 2183159965891 := branch79
    simpa only [q80, if_neg (by decide : ¬ 2983842709 < 187489), s79, rhs] using
      (show (409038141380366287 : ℕ) - 433 * (2183159965891 - 15968) = 408092833122049628 by decide)
  have s81 : q81 2983842709 = 407163304358388988 := by
    have rhs : q80 (2983842709 / 439) = 2117377610161 := branch80
    simpa only [q81, if_neg (by decide : ¬ 2983842709 < 192721), s80, rhs] using
      (show (408092833122049628 : ℕ) - 439 * (2117377610161 - 16401) = 407163304358388988 by decide)
  have s82 : q82 2983842709 = 406244723815533993 := by
    have rhs : q81 (2983842709 / 443) = 2073545260305 := branch81
    simpa only [q82, if_neg (by decide : ¬ 2983842709 < 196249), s81, rhs] using
      (show (407163304358388988 : ℕ) - 443 * (2073545260305 - 16840) = 406244723815533993 by decide)
  have s83 : q83 2983842709 = 405340988401110044 := by
    have rhs : q82 (2983842709 / 449) = 2012773768784 := branch82
    simpa only [q83, if_neg (by decide : ¬ 2983842709 < 201601), s82, rhs] using
      (show (406244723815533993 : ℕ) - 449 * (2012773768784 - 17283) = 405340988401110044 by decide)
  have s84 : q84 2983842709 = 404455697551714033 := by
    have rhs : q83 (2983842709 / 457) = 1937179119255 := branch83
    simpa only [q84, if_neg (by decide : ¬ 2983842709 < 208849), s83, rhs] using
      (show (405340988401110044 : ℕ) - 457 * (1937179119255 - 17732) = 404455697551714033 by decide)
  exact s84

#print axioms part02

end OMA.S_mo_212985.SixthRough


set_option maxRecDepth 160000
set_option maxHeartbeats 0

namespace OMA.S_mo_212985.SixthRough

open RoughRecursion FifthRough

private theorem branch84 : q84 6472543 = 1898467312188 := by fourth_kernel_rfl
private theorem branch85 : q85 6444584 = 1876995068730 := by fourth_kernel_rfl
private theorem branch86 : q86 6389384 = 1839944421404 := by fourth_kernel_rfl
private theorem branch87 : q87 6229316 = 1743641661104 := by fourth_kernel_rfl
private theorem branch88 : q88 6126987 = 1682082905581 := by fourth_kernel_rfl
private theorem branch89 : q89 6077072 = 1650435036073 := by fourth_kernel_rfl
private theorem branch90 : q90 5979644 = 1593542187101 := by fourth_kernel_rfl
private theorem branch91 : q91 5932092 = 1564088471469 := by fourth_kernel_rfl
private theorem branch92 : q92 5862166 = 1523203196018 := by fourth_kernel_rfl
private theorem branch93 : q93 5727145 = 1449824898187 := by fourth_kernel_rfl
private theorem branch94 : q94 5705244 = 1435047537656 := by fourth_kernel_rfl
private theorem branch95 : q95 5515420 = 1337089397555 := by fourth_kernel_rfl
private theorem branch96 : q96 5454922 = 1304664515769 := by fourth_kernel_rfl
private theorem branch97 : q97 5356988 = 1254713418846 := by fourth_kernel_rfl
private theorem branch98 : q98 5299898 = 1224889904537 := by fourth_kernel_rfl
private theorem branch99 : q99 5244011 = 1196233748600 := by fourth_kernel_rfl
private theorem branch100 : q100 5225643 = 1184952771220 := by fourth_kernel_rfl
private theorem branch101 : q101 5171304 = 1157476337946 := by fourth_kernel_rfl
private theorem branch102 : q102 5083207 = 1115422744019 := by fourth_kernel_rfl
private theorem branch103 : q103 5031775 = 1090214228802 := by fourth_kernel_rfl
private theorem branch104 : q104 4981373 = 1065831482914 := by fourth_kernel_rfl
private theorem branch105 : q105 4964796 = 1056356505002 := by fourth_kernel_rfl
private theorem branch106 : q106 4915721 = 1032909976397 := by fourth_kernel_rfl
private theorem branch107 : q107 4867606 = 1010236514277 := by fourth_kernel_rfl
private theorem branch108 : q108 4836049 = 994698811747 := by fourth_kernel_rfl
private theorem branch109 : q109 4820424 = 986058210016 := by fourth_kernel_rfl
private theorem branch110 : q110 4728752 = 946352869880 := by fourth_kernel_rfl
private theorem branch111 : q111 4654980 = 914659041850 := by fourth_kernel_rfl

theorem part03 (s84 : q84 2983842709 = 404455697551714033) :
    q112 2983842709 = 384445363030195167 := by
  have s85 : q85 2983842709 = 403580504129180494 := by
    have rhs : q84 (2983842709 / 461) = 1898467312188 := branch84
    simpa only [q85, if_neg (by decide : ¬ 2983842709 < 212521), s84, rhs] using
      (show (404455697551714033 : ℕ) - 461 * (1898467312188 - 18189) = 403580504129180494 by decide)
  have s86 : q86 2983842709 = 402711455420993454 := by
    have rhs : q85 (2983842709 / 463) = 1876995068730 := branch85
    simpa only [q86, if_neg (by decide : ¬ 2983842709 < 214369), s85, rhs] using
      (show (403580504129180494 : ℕ) - 463 * (1876995068730 - 18650) = 402711455420993454 by decide)
  have s87 : q87 2983842709 = 401852201385123557 := by
    have rhs : q86 (2983842709 / 467) = 1839944421404 := branch86
    simpa only [q87, if_neg (by decide : ¬ 2983842709 < 218089), s86, rhs] using
      (show (402711455420993454 : ℕ) - 467 * (1839944421404 - 19113) = 401852201385123557 by decide)
  have s88 : q88 2983842709 = 401016997038833561 := by
    have rhs : q87 (2983842709 / 479) = 1743641661104 := branch87
    simpa only [q88, if_neg (by decide : ¬ 2983842709 < 229441), s87, rhs] using
      (show (401852201385123557 : ℕ) - 479 * (1743641661104 - 19580) = 401016997038833561 by decide)
  have s89 : q89 2983842709 = 400197822673584347 := by
    have rhs : q88 (2983842709 / 487) = 1682082905581 := branch88
    simpa only [q89, if_neg (by decide : ¬ 2983842709 < 237169), s88, rhs] using
      (show (401016997038833561 : ℕ) - 487 * (1682082905581 - 20059) = 400197822673584347 by decide)
  have s90 : q90 2983842709 = 399387459080960590 := by
    have rhs : q89 (2983842709 / 491) = 1650435036073 := branch89
    simpa only [q90, if_neg (by decide : ¬ 2983842709 < 241081), s89, rhs] using
      (show (400197822673584347 : ℕ) - 491 * (1650435036073 - 20546) = 399387459080960590 by decide)
  have s91 : q91 2983842709 = 398592281540094654 := by
    have rhs : q90 (2983842709 / 499) = 1593542187101 := branch90
    simpa only [q91, if_neg (by decide : ¬ 2983842709 < 249001), s90, rhs] using
      (show (399387459080960590 : ℕ) - 499 * (1593542187101 - 21037) = 398592281540094654 by decide)
  have s92 : q92 2983842709 = 397805545049778355 := by
    have rhs : q91 (2983842709 / 503) = 1564088471469 := branch91
    simpa only [q92, if_neg (by decide : ¬ 2983842709 < 253009), s91, rhs] using
      (show (398592281540094654 : ℕ) - 503 * (1564088471469 - 21536) = 397805545049778355 by decide)
  have s93 : q93 2983842709 = 397030234634223044 := by
    have rhs : q92 (2983842709 / 509) = 1523203196018 := branch92
    simpa only [q93, if_neg (by decide : ¬ 2983842709 < 259081), s92, rhs] using
      (show (397805545049778355 : ℕ) - 509 * (1523203196018 - 22039) = 397030234634223044 by decide)
  have s94 : q94 2983842709 = 396274875874015125 := by
    have rhs : q93 (2983842709 / 521) = 1449824898187 := branch93
    simpa only [q94, if_neg (by decide : ¬ 2983842709 < 271441), s93, rhs] using
      (show (397030234634223044 : ℕ) - 521 * (1449824898187 - 22548) = 396274875874015125 by decide)
  have s95 : q95 2983842709 = 395524346023886124 := by
    have rhs : q94 (2983842709 / 523) = 1435047537656 := branch94
    simpa only [q95, if_neg (by decide : ¬ 2983842709 < 273529), s94, rhs] using
      (show (396274875874015125 : ℕ) - 523 * (1435047537656 - 23069) = 395524346023886124 by decide)
  have s96 : q96 2983842709 = 394800980672572141 := by
    have rhs : q95 (2983842709 / 541) = 1337089397555 := branch95
    simpa only [q96, if_neg (by decide : ¬ 2983842709 < 292681), s95, rhs] using
      (show (395524346023886124 : ℕ) - 541 * (1337089397555 - 23592) = 394800980672572141 by decide)
  have s97 : q97 2983842709 = 394087329195647249 := by
    have rhs : q96 (2983842709 / 547) = 1304664515769 := branch96
    simpa only [q97, if_neg (by decide : ¬ 2983842709 < 299209), s96, rhs] using
      (show (394800980672572141 : ℕ) - 547 * (1304664515769 - 24133) = 394087329195647249 by decide)
  have s98 : q98 2983842709 = 393388453835096787 := by
    have rhs : q97 (2983842709 / 557) = 1254713418846 := branch97
    simpa only [q98, if_neg (by decide : ¬ 2983842709 < 310249), s97, rhs] using
      (show (394087329195647249 : ℕ) - 557 * (1254713418846 - 24680) = 393388453835096787 by decide)
  have s99 : q99 2983842709 = 392698840833050887 := by
    have rhs : q98 (2983842709 / 563) = 1224889904537 := branch98
    simpa only [q99, if_neg (by decide : ¬ 2983842709 < 316969), s98, rhs] using
      (show (393388453835096787 : ℕ) - 563 * (1224889904537 - 25237) = 392698840833050887 by decide)
  have s100 : q100 2983842709 = 392018183844777687 := by
    have rhs : q99 (2983842709 / 569) = 1196233748600 := branch99
    simpa only [q100, if_neg (by decide : ¬ 2983842709 < 323761), s99, rhs] using
      (show (392698840833050887 : ℕ) - 569 * (1196233748600 - 25800) = 392018183844777687 by decide)
  have s101 : q101 2983842709 = 391341575827467766 := by
    have rhs : q100 (2983842709 / 571) = 1184952771220 := branch100
    simpa only [q101, if_neg (by decide : ¬ 2983842709 < 326041), s100, rhs] using
      (show (392018183844777687 : ℕ) - 571 * (1184952771220 - 26369) = 391341575827467766 by decide)
  have s102 : q102 2983842709 = 390673711996017304 := by
    have rhs : q101 (2983842709 / 577) = 1157476337946 := branch101
    simpa only [q102, if_neg (by decide : ¬ 2983842709 < 332929), s101, rhs] using
      (show (391341575827467766 : ℕ) - 577 * (1157476337946 - 26940) = 390673711996017304 by decide)
  have s103 : q103 2983842709 = 390018958861430630 := by
    have rhs : q102 (2983842709 / 587) = 1115422744019 := branch102
    simpa only [q103, if_neg (by decide : ¬ 2983842709 < 344569), s102, rhs] using
      (show (390673711996017304 : ℕ) - 587 * (1115422744019 - 27517) = 390018958861430630 by decide)
  have s104 : q104 2983842709 = 389372461840416716 := by
    have rhs : q103 (2983842709 / 593) = 1090214228802 := branch103
    simpa only [q104, if_neg (by decide : ¬ 2983842709 < 351649), s103, rhs] using
      (show (390018958861430630 : ℕ) - 593 * (1090214228802 - 28104) = 389372461840416716 by decide)
  have s105 : q105 2983842709 = 388734028799340733 := by
    have rhs : q104 (2983842709 / 599) = 1065831482914 := branch104
    simpa only [q105, if_neg (by decide : ¬ 2983842709 < 358801), s104, rhs] using
      (show (389372461840416716 : ℕ) - 599 * (1065831482914 - 28697) = 388734028799340733 by decide)
  have s106 : q106 2983842709 = 388099158557441427 := by
    have rhs : q105 (2983842709 / 601) = 1056356505002 := branch105
    simpa only [q106, if_neg (by decide : ¬ 2983842709 < 361201), s105, rhs] using
      (show (388734028799340733 : ℕ) - 601 * (1056356505002 - 29296) = 388099158557441427 by decide)
  have s107 : q107 2983842709 = 387472182219915927 := by
    have rhs : q106 (2983842709 / 607) = 1032909976397 := branch106
    simpa only [q107, if_neg (by decide : ¬ 2983842709 < 368449), s106, rhs] using
      (show (388099158557441427 : ℕ) - 607 * (1032909976397 - 29897) = 387472182219915927 by decide)
  have s108 : q108 2983842709 = 386852907255363078 := by
    have rhs : q107 (2983842709 / 613) = 1010236514277 := branch107
    simpa only [q108, if_neg (by decide : ¬ 2983842709 < 375769), s107, rhs] using
      (show (387472182219915927 : ℕ) - 613 * (1010236514277 - 30504) = 386852907255363078 by decide)
  have s109 : q109 2983842709 = 386239178107714368 := by
    have rhs : q108 (2983842709 / 617) = 994698811747 := branch108
    simpa only [q109, if_neg (by decide : ¬ 2983842709 < 380689), s108, rhs] using
      (show (386852907255363078 : ℕ) - 617 * (994698811747 - 31117) = 386239178107714368 by decide)
  have s110 : q110 2983842709 = 385628808095357810 := by
    have rhs : q109 (2983842709 / 619) = 986058210016 := branch109
    simpa only [q110, if_neg (by decide : ¬ 2983842709 < 383161), s109, rhs] using
      (show (386239178107714368 : ℕ) - 619 * (986058210016 - 31734) = 385628808095357810 by decide)
  have s111 : q111 2983842709 = 385031659454878273 := by
    have rhs : q110 (2983842709 / 631) = 946352869880 := branch110
    simpa only [q111, if_neg (by decide : ¬ 2983842709 < 398161), s110, rhs] using
      (show (385628808095357810 : ℕ) - 631 * (946352869880 - 32353) = 385031659454878273 by decide)
  have s112 : q112 2983842709 = 384445363030195167 := by
    have rhs : q111 (2983842709 / 641) = 914659041850 := branch111
    simpa only [q112, if_neg (by decide : ¬ 2983842709 < 410881), s111, rhs] using
      (show (385031659454878273 : ℕ) - 641 * (914659041850 - 32984) = 384445363030195167 by decide)
  exact s112

#print axioms part03

end OMA.S_mo_212985.SixthRough


set_option maxRecDepth 160000
set_option maxHeartbeats 0

namespace OMA.S_mo_212985.SixthRough

open RoughRecursion FifthRough

private theorem branch112 : q112 4640501 = 907023441232 := by fourth_kernel_rfl
private theorem branch113 : q113 4611812 = 893745923251 := by fourth_kernel_rfl
private theorem branch114 : q114 4569437 = 875310556713 := by fourth_kernel_rfl
private theorem branch115 : q115 4527834 = 857363924800 := by fourth_kernel_rfl
private theorem branch116 : q116 4514134 = 850349591090 := by fourth_kernel_rfl
private theorem branch117 : q117 4433644 = 818049301270 := by fourth_kernel_rfl
private theorem branch118 : q118 4407448 = 806434021293 := by fourth_kernel_rfl
private theorem branch119 : q119 4368730 = 790424236183 := by fourth_kernel_rfl
private theorem branch120 : q120 4318151 = 770519069675 := by fourth_kernel_rfl
private theorem branch121 : q121 4256551 = 746874174269 := by fourth_kernel_rfl
private theorem branch122 : q122 4208522 = 728408900582 := by fourth_kernel_rfl
private theorem branch123 : q123 4149989 = 706400508557 := by fourth_kernel_rfl
private theorem branch124 : q124 4104322 = 689408360241 := by fourth_kernel_rfl
private theorem branch125 : q125 4070726 = 676594122253 := by fourth_kernel_rfl
private theorem branch126 : q126 4037676 = 664150704441 := by fourth_kernel_rfl
private theorem branch127 : q127 4015939 = 655569044959 := by fourth_kernel_rfl
private theorem branch128 : q128 3973159 = 640216990116 := by fourth_kernel_rfl
private theorem branch129 : q129 3941668 = 628794148469 := by fourth_kernel_rfl
private theorem branch130 : q130 3920949 = 620896533919 := by fourth_kernel_rfl
private theorem branch131 : q131 3880159 = 606574426193 := by fourth_kernel_rfl
private theorem branch132 : q132 3860081 = 599131010214 := by fourth_kernel_rfl
private theorem branch133 : q133 3791413 = 576470319327 := by fourth_kernel_rfl
private theorem branch134 : q134 3743842 = 560911375910 := by fourth_kernel_rfl
private theorem branch135 : q135 3688309 = 542992858855 := by fourth_kernel_rfl
private theorem branch136 : q136 3679214 = 539337210549 := by fourth_kernel_rfl
private theorem branch137 : q137 3634400 = 525082381709 := by fourth_kernel_rfl
private theorem branch138 : q138 3625568 = 521470790224 := by fourth_kernel_rfl
private theorem branch139 : q139 3608032 = 515353493117 := by fourth_kernel_rfl

theorem part04 (s112 : q112 2983842709 = 384445363030195167) :
    q140 2983842709 = 370470740844296382 := by
  have s113 : q113 2983842709 = 383862146979103866 := by
    have rhs : q112 (2983842709 / 643) = 907023441232 := branch112
    simpa only [q113, if_neg (by decide : ¬ 2983842709 < 413449), s112, rhs] using
      (show (384445363030195167 : ℕ) - 643 * (907023441232 - 33625) = 383862146979103866 by decide)
  have s114 : q114 2983842709 = 383283893388931865 := by
    have rhs : q113 (2983842709 / 647) = 893745923251 := branch113
    simpa only [q114, if_neg (by decide : ¬ 2983842709 < 418609), s113, rhs] using
      (show (383862146979103866 : ℕ) - 647 * (893745923251 - 34268) = 383283893388931865 by decide)
  have s115 : q115 2983842709 = 382712315618197771 := by
    have rhs : q114 (2983842709 / 653) = 875310556713 := branch114
    simpa only [q115, if_neg (by decide : ¬ 2983842709 < 426409), s114, rhs] using
      (show (383283893388931865 : ℕ) - 653 * (875310556713 - 34915) = 382712315618197771 by decide)
  have s116 : q116 2983842709 = 382147312815193883 := by
    have rhs : q115 (2983842709 / 659) = 857363924800 := branch115
    simpa only [q116, if_neg (by decide : ¬ 2983842709 < 434281), s115, rhs] using
      (show (382712315618197771 : ℕ) - 659 * (857363924800 - 35568) = 382147312815193883 by decide)
  have s117 : q117 2983842709 = 381585231759429440 := by
    have rhs : q116 (2983842709 / 661) = 850349591090 := branch116
    simpa only [q117, if_neg (by decide : ¬ 2983842709 < 436921), s116, rhs] using
      (show (382147312815193883 : ℕ) - 661 * (850349591090 - 36227) = 381585231759429440 by decide)
  have s118 : q118 2983842709 = 381034684604500354 := by
    have rhs : q117 (2983842709 / 673) = 818049301270 := branch117
    simpa only [q118, if_neg (by decide : ¬ 2983842709 < 452929), s117, rhs] using
      (show (381585231759429440 : ℕ) - 673 * (818049301270 - 36888) = 381034684604500354 by decide)
  have s119 : q119 2983842709 = 380488728797513790 := by
    have rhs : q118 (2983842709 / 677) = 806434021293 := branch118
    simpa only [q119, if_neg (by decide : ¬ 2983842709 < 458329), s118, rhs] using
      (show (381034684604500354 : ℕ) - 677 * (806434021293 - 37561) = 380488728797513790 by decide)
  have s120 : q120 2983842709 = 379948869070317355 := by
    have rhs : q119 (2983842709 / 683) = 790424236183 := branch119
    simpa only [q120, if_neg (by decide : ¬ 2983842709 < 466489), s119, rhs] using
      (show (380488728797513790 : ℕ) - 683 * (790424236183 - 38238) = 379948869070317355 by decide)
  have s121 : q121 2983842709 = 379416440420066341 := by
    have rhs : q120 (2983842709 / 691) = 770519069675 := branch120
    simpa only [q121, if_neg (by decide : ¬ 2983842709 < 477481), s120, rhs] using
      (show (379948869070317355 : ℕ) - 691 * (770519069675 - 38921) = 379416440420066341 by decide)
  have s122 : q122 2983842709 = 378892881651671784 := by
    have rhs : q121 (2983842709 / 701) = 746874174269 := branch121
    simpa only [q122, if_neg (by decide : ¬ 2983842709 < 491401), s121, rhs] using
      (show (379416440420066341 : ℕ) - 701 * (746874174269 - 39612) = 378892881651671784 by decide)
  have s123 : q123 2983842709 = 378376439769741063 := by
    have rhs : q122 (2983842709 / 709) = 728408900582 := branch122
    simpa only [q123, if_neg (by decide : ¬ 2983842709 < 502681), s122, rhs] using
      (show (378892881651671784 : ℕ) - 709 * (728408900582 - 40313) = 378376439769741063 by decide)
  have s124 : q124 2983842709 = 377868537833583398 := by
    have rhs : q123 (2983842709 / 719) = 706400508557 := branch123
    simpa only [q124, if_neg (by decide : ¬ 2983842709 < 516961), s123, rhs] using
      (show (378376439769741063 : ℕ) - 719 * (706400508557 - 41022) = 377868537833583398 by decide)
  have s125 : q125 2983842709 = 377367337986033898 := by
    have rhs : q124 (2983842709 / 727) = 689408360241 := branch124
    simpa only [q125, if_neg (by decide : ¬ 2983842709 < 528529), s124, rhs] using
      (show (377868537833583398 : ℕ) - 727 * (689408360241 - 41741) = 377367337986033898 by decide)
  have s126 : q126 2983842709 = 376871394525551493 := by
    have rhs : q125 (2983842709 / 733) = 676594122253 := branch125
    simpa only [q126, if_neg (by decide : ¬ 2983842709 < 537289), s125, rhs] using
      (show (377367337986033898 : ℕ) - 733 * (676594122253 - 42468) = 376871394525551493 by decide)
  have s127 : q127 2983842709 = 376380587186895133 := by
    have rhs : q126 (2983842709 / 739) = 664150704441 := branch126
    simpa only [q127, if_neg (by decide : ¬ 2983842709 < 546121), s126, rhs] using
      (show (376871394525551493 : ℕ) - 739 * (664150704441 - 43201) = 376380587186895133 by decide)
  have s128 : q128 2983842709 = 375893499419138016 := by
    have rhs : q127 (2983842709 / 743) = 655569044959 := branch127
    simpa only [q128, if_neg (by decide : ¬ 2983842709 < 552049), s127, rhs] using
      (show (376380587186895133 : ℕ) - 743 * (655569044959 - 43940) = 375893499419138016 by decide)
  have s129 : q129 2983842709 = 375412696493117833 := by
    have rhs : q128 (2983842709 / 751) = 640216990116 := branch128
    simpa only [q129, if_neg (by decide : ¬ 2983842709 < 564001), s128, rhs] using
      (show (375893499419138016 : ℕ) - 751 * (640216990116 - 44683) = 375412696493117833 by decide)
  have s130 : q130 2983842709 = 374936699357120338 := by
    have rhs : q129 (2983842709 / 757) = 628794148469 := branch129
    simpa only [q130, if_neg (by decide : ¬ 2983842709 < 573049), s129, rhs] using
      (show (375412696493117833 : ℕ) - 757 * (628794148469 - 45434) = 374936699357120338 by decide)
  have s131 : q131 2983842709 = 374464197129959330 := by
    have rhs : q130 (2983842709 / 761) = 620896533919 := branch130
    simpa only [q131, if_neg (by decide : ¬ 2983842709 < 579121), s130, rhs] using
      (show (374936699357120338 : ℕ) - 761 * (620896533919 - 46191) = 374464197129959330 by decide)
  have s132 : q132 2983842709 = 373997741432323001 := by
    have rhs : q131 (2983842709 / 769) = 606574426193 := branch131
    simpa only [q132, if_neg (by decide : ¬ 2983842709 < 591361), s131, rhs] using
      (show (374464197129959330 : ℕ) - 769 * (606574426193 - 46952) = 373997741432323001 by decide)
  have s133 : q133 2983842709 = 373534613198315912 := by
    have rhs : q132 (2983842709 / 773) = 599131010214 := branch132
    simpa only [q133, if_neg (by decide : ¬ 2983842709 < 597529), s132, rhs] using
      (show (373997741432323001 : ℕ) - 773 * (599131010214 - 47721) = 373534613198315912 by decide)
  have s134 : q134 2983842709 = 373080931095170341 := by
    have rhs : q133 (2983842709 / 787) = 576470319327 := branch133
    simpa only [q134, if_neg (by decide : ¬ 2983842709 < 619369), s133, rhs] using
      (show (373534613198315912 : ℕ) - 787 * (576470319327 - 48494) = 373080931095170341 by decide)
  have s135 : q135 2983842709 = 372633884767847028 := by
    have rhs : q134 (2983842709 / 797) = 560911375910 := branch134
    simpa only [q135, if_neg (by decide : ¬ 2983842709 < 635209), s134, rhs] using
      (show (373080931095170341 : ℕ) - 797 * (560911375910 - 49281) = 372633884767847028 by decide)
  have s136 : q136 2983842709 = 372194603585546435 := by
    have rhs : q135 (2983842709 / 809) = 542992858855 := branch135
    simpa only [q136, if_neg (by decide : ¬ 2983842709 < 654481), s135, rhs] using
      (show (372633884767847028 : ℕ) - 809 * (542992858855 - 50078) = 372194603585546435 by decide)
  have s137 : q137 2983842709 = 371757201149060553 := by
    have rhs : q136 (2983842709 / 811) = 539337210549 := branch136
    simpa only [q137, if_neg (by decide : ¬ 2983842709 < 657721), s136, rhs] using
      (show (372194603585546435 : ℕ) - 811 * (539337210549 - 50887) = 371757201149060553 by decide)
  have s138 : q138 2983842709 = 371326108556121522 := by
    have rhs : q137 (2983842709 / 821) = 525082381709 := branch137
    simpa only [q138, if_neg (by decide : ¬ 2983842709 < 674041), s137, rhs] using
      (show (371757201149060553 : ℕ) - 821 * (525082381709 - 51698) = 371326108556121522 by decide)
  have s139 : q139 2983842709 = 370896938138990307 := by
    have rhs : q138 (2983842709 / 823) = 521470790224 := branch138
    simpa only [q139, if_neg (by decide : ¬ 2983842709 < 677329), s138, rhs] using
      (show (371326108556121522 : ℕ) - 823 * (521470790224 - 52519) = 370896938138990307 by decide)
  have s140 : q140 2983842709 = 370470740844296382 := by
    have rhs : q139 (2983842709 / 827) = 515353493117 := branch139
    simpa only [q140, if_neg (by decide : ¬ 2983842709 < 683929), s139, rhs] using
      (show (370896938138990307 : ℕ) - 827 * (515353493117 - 53342) = 370470740844296382 by decide)
  exact s140

#print axioms part04

end OMA.S_mo_212985.SixthRough


set_option maxRecDepth 160000
set_option maxHeartbeats 0

namespace OMA.S_mo_212985.SixthRough

open RoughRecursion FifthRough

private theorem branch140 : q140 3599327 = 511813165856 := by fourth_kernel_rfl
private theorem branch141 : q141 3556427 = 498540327439 := by fourth_kernel_rfl
private theorem branch142 : q142 3498057 = 481276831215 := by fourth_kernel_rfl
private theorem branch143 : q143 3481730 = 475965482601 := by fourth_kernel_rfl
private theorem branch144 : q144 3473623 = 472902677795 := by fourth_kernel_rfl
private theorem branch145 : q145 3457523 = 467656110310 := by fourth_kernel_rfl
private theorem branch146 : q146 3402329 = 451702618568 := by fourth_kernel_rfl
private theorem branch147 : q147 3386881 = 446731675666 := by fourth_kernel_rfl
private theorem branch148 : q148 3379210 = 443896813301 := by fourth_kernel_rfl
private theorem branch149 : q149 3363971 = 438957396021 := by fourth_kernel_rfl
private theorem branch150 : q150 3289793 = 418910748749 := by fourth_kernel_rfl
private theorem branch151 : q151 3275348 = 414448196142 := by fourth_kernel_rfl
private theorem branch152 : q152 3246836 = 406472820330 := by fourth_kernel_rfl
private theorem branch153 : q153 3211886 = 396958339474 := by fourth_kernel_rfl
private theorem branch154 : q154 3184463 = 389323711588 := by fourth_kernel_rfl
private theorem branch155 : q155 3170927 = 385317035018 := by fourth_kernel_rfl
private theorem branch156 : q156 3150837 = 379730290690 := by fourth_kernel_rfl
private theorem branch157 : q157 3130999 = 374363237220 := by fourth_kernel_rfl
private theorem branch158 : q158 3085669 = 362754754392 := by fourth_kernel_rfl
private theorem branch159 : q159 3072958 = 359124887417 := by fourth_kernel_rfl
private theorem branch160 : q160 3054086 = 354139872448 := by fourth_kernel_rfl
private theorem branch161 : q161 3035445 = 349234393414 := by fourth_kernel_rfl
private theorem branch162 : q162 3010941 = 343021380769 := by fourth_kernel_rfl
private theorem branch163 : q163 2992821 = 338291886985 := by fourth_kernel_rfl
private theorem branch164 : q164 2957227 = 329596611443 := by fourth_kernel_rfl
private theorem branch165 : q165 2945550 = 326512757263 := by fourth_kernel_rfl
private theorem branch166 : q166 2928206 = 322119059760 := by fourth_kernel_rfl
private theorem branch167 : q167 2922470 = 320371715106 := by fourth_kernel_rfl

theorem part05 (s140 : q140 2983842709 = 370470740844296382) :
    q168 2983842709 = 360100655855595634 := by
  have s141 : q141 2983842709 = 370046447774707859 := by
    have rhs : q140 (2983842709 / 829) = 511813165856 := branch140
    simpa only [q141, if_neg (by decide : ¬ 2983842709 < 687241), s140, rhs] using
      (show (370470740844296382 : ℕ) - 829 * (511813165856 - 54169) = 370046447774707859 by decide)
  have s142 : q142 2983842709 = 369628172486129860 := by
    have rhs : q141 (2983842709 / 839) = 498540327439 := branch141
    simpa only [q142, if_neg (by decide : ¬ 2983842709 < 703921), s141, rhs] using
      (show (370046447774707859 : ℕ) - 839 * (498540327439 - 54998) = 369628172486129860 by decide)
  have s143 : q143 2983842709 = 369217643396732426 := by
    have rhs : q142 (2983842709 / 853) = 481276831215 := branch142
    simpa only [q143, if_neg (by decide : ¬ 2983842709 < 727609), s142, rhs] using
      (show (369628172486129860 : ℕ) - 853 * (481276831215 - 55837) = 369217643396732426 by decide)
  have s144 : q144 2983842709 = 368809741026726699 := by
    have rhs : q143 (2983842709 / 857) = 475965482601 := branch143
    simpa only [q144, if_neg (by decide : ¬ 2983842709 < 734449), s143, rhs] using
      (show (369217643396732426 : ℕ) - 857 * (475965482601 - 56690) = 368809741026726699 by decide)
  have s145 : q145 2983842709 = 368403517675933667 := by
    have rhs : q144 (2983842709 / 859) = 472902677795 := branch144
    simpa only [q145, if_neg (by decide : ¬ 2983842709 < 737881), s144, rhs] using
      (show (368809741026726699 : ℕ) - 859 * (472902677795 - 57547) = 368403517675933667 by decide)
  have s146 : q146 2983842709 = 367999930503140515 := by
    have rhs : q145 (2983842709 / 863) = 467656110310 := branch145
    simpa only [q146, if_neg (by decide : ¬ 2983842709 < 744769), s145, rhs] using
      (show (368403517675933667 : ℕ) - 863 * (467656110310 - 58406) = 367999930503140515 by decide)
  have s147 : q147 2983842709 = 367603787358635292 := by
    have rhs : q146 (2983842709 / 877) = 451702618568 := branch146
    simpa only [q147, if_neg (by decide : ¬ 2983842709 < 769129), s146, rhs] using
      (show (367999930503140515 : ℕ) - 877 * (451702618568 - 59269) = 367603787358635292 by decide)
  have s148 : q148 2983842709 = 367210216805362172 := by
    have rhs : q147 (2983842709 / 881) = 446731675666 := branch147
    simpa only [q148, if_neg (by decide : ¬ 2983842709 < 776161), s147, rhs] using
      (show (367603787358635292 : ℕ) - 881 * (446731675666 - 60146) = 367210216805362172 by decide)
  have s149 : q149 2983842709 = 366818255973104230 := by
    have rhs : q148 (2983842709 / 883) = 443896813301 := branch148
    simpa only [q149, if_neg (by decide : ¬ 2983842709 < 779689), s148, rhs] using
      (show (367210216805362172 : ℕ) - 883 * (443896813301 - 61027) = 366818255973104230 by decide)
  have s150 : q150 2983842709 = 366428900817747773 := by
    have rhs : q149 (2983842709 / 887) = 438957396021 := branch149
    simpa only [q150, if_neg (by decide : ¬ 2983842709 < 786769), s149, rhs] using
      (show (366818255973104230 : ℕ) - 887 * (438957396021 - 61910) = 366428900817747773 by decide)
  have s151 : q151 2983842709 = 366048948825589309 := by
    have rhs : q150 (2983842709 / 907) = 418910748749 := branch150
    simpa only [q151, if_neg (by decide : ¬ 2983842709 < 822649), s150, rhs] using
      (show (366428900817747773 : ℕ) - 907 * (418910748749 - 62797) = 366048948825589309 by decide)
  have s152 : q152 2983842709 = 365671386576938291 := by
    have rhs : q151 (2983842709 / 911) = 414448196142 := branch151
    simpa only [q152, if_neg (by decide : ¬ 2983842709 < 829921), s151, rhs] using
      (show (366048948825589309 : ℕ) - 911 * (414448196142 - 63704) = 365671386576938291 by decide)
  have s153 : q153 2983842709 = 365297838114436206 := by
    have rhs : q152 (2983842709 / 919) = 406472820330 := branch152
    simpa only [q153, if_neg (by decide : ¬ 2983842709 < 844561), s152, rhs] using
      (show (365671386576938291 : ℕ) - 919 * (406472820330 - 64615) = 365297838114436206 by decide)
  have s154 : q154 2983842709 = 364929063877945946 := by
    have rhs : q153 (2983842709 / 929) = 396958339474 := branch153
    simpa only [q154, if_neg (by decide : ¬ 2983842709 < 863041), s153, rhs] using
      (show (365297838114436206 : ℕ) - 929 * (396958339474 - 65534) = 364929063877945946 by decide)
  have s155 : q155 2983842709 = 364564267622463821 := by
    have rhs : q154 (2983842709 / 937) = 389323711588 := branch154
    simpa only [q155, if_neg (by decide : ¬ 2983842709 < 877969), s154, rhs] using
      (show (364929063877945946 : ℕ) - 937 * (389323711588 - 66463) = 364564267622463821 by decide)
  have s156 : q156 2983842709 = 364201684355935283 := by
    have rhs : q155 (2983842709 / 941) = 385317035018 := branch155
    simpa only [q156, if_neg (by decide : ¬ 2983842709 < 885481), s155, rhs] using
      (show (364564267622463821 : ℕ) - 941 * (385317035018 - 67400) = 364201684355935283 by decide)
  have s157 : q157 2983842709 = 363842079835370780 := by
    have rhs : q156 (2983842709 / 947) = 379730290690 := branch156
    simpa only [q157, if_neg (by decide : ¬ 2983842709 < 896809), s156, rhs] using
      (show (364201684355935283 : ℕ) - 947 * (379730290690 - 68341) = 363842079835370780 by decide)
  have s158 : q158 2983842709 = 363485311736331584 := by
    have rhs : q157 (2983842709 / 953) = 374363237220 := branch157
    simpa only [q158, if_neg (by decide : ¬ 2983842709 < 908209), s157, rhs] using
      (show (363842079835370780 : ℕ) - 953 * (374363237220 - 69288) = 363485311736331584 by decide)
  have s159 : q159 2983842709 = 363134527956757567 := by
    have rhs : q158 (2983842709 / 967) = 362754754392 := branch158
    simpa only [q159, if_neg (by decide : ¬ 2983842709 < 935089), s158, rhs] using
      (show (363485311736331584 : ℕ) - 967 * (362754754392 - 70241) = 363134527956757567 by decide)
  have s160 : q160 2983842709 = 362785817760218628 := by
    have rhs : q159 (2983842709 / 971) = 359124887417 := branch159
    simpa only [q160, if_neg (by decide : ¬ 2983842709 < 942841), s159, rhs] using
      (show (363134527956757567 : ℕ) - 971 * (359124887417 - 71208) = 362785817760218628 by decide)
  have s161 : q161 2983842709 = 362439823175355815 := by
    have rhs : q160 (2983842709 / 977) = 354139872448 := branch160
    simpa only [q161, if_neg (by decide : ¬ 2983842709 < 954529), s160, rhs] using
      (show (362785817760218628 : ℕ) - 977 * (354139872448 - 72179) = 362439823175355815 by decide)
  have s162 : q162 2983842709 = 362096525838542201 := by
    have rhs : q161 (2983842709 / 983) = 349234393414 := branch161
    simpa only [q162, if_neg (by decide : ¬ 2983842709 < 966289), s161, rhs] using
      (show (362439823175355815 : ℕ) - 983 * (349234393414 - 73156) = 362096525838542201 by decide)
  have s163 : q163 2983842709 = 361756591723671871 := by
    have rhs : q162 (2983842709 / 991) = 343021380769 := branch162
    simpa only [q163, if_neg (by decide : ¬ 2983842709 < 982081), s162, rhs] using
      (show (362096525838542201 : ℕ) - 991 * (343021380769 - 74139) = 361756591723671871 by decide)
  have s164 : q164 2983842709 = 361419314787252436 := by
    have rhs : q163 (2983842709 / 997) = 338291886985 := branch163
    simpa only [q164, if_neg (by decide : ¬ 2983842709 < 994009), s163, rhs] using
      (show (361756591723671871 : ℕ) - 997 * (338291886985 - 75130) = 361419314787252436 by decide)
  have s165 : q165 2983842709 = 361086751883118592 := by
    have rhs : q164 (2983842709 / 1009) = 329596611443 := branch164
    simpa only [q165, if_neg (by decide : ¬ 2983842709 < 1018081), s164, rhs] using
      (show (361419314787252436 : ℕ) - 1009 * (329596611443 - 76127) = 361086751883118592 by decide)
  have s166 : q166 2983842709 = 360755994538149941 := by
    have rhs : q165 (2983842709 / 1013) = 326512757263 := branch165
    simpa only [q166, if_neg (by decide : ¬ 2983842709 < 1026169), s165, rhs] using
      (show (361086751883118592 : ℕ) - 1013 * (326512757263 - 77136) = 360755994538149941 by decide)
  have s167 : q167 2983842709 = 360427755295888332 := by
    have rhs : q166 (2983842709 / 1019) = 322119059760 := branch166
    simpa only [q167, if_neg (by decide : ¬ 2983842709 < 1038361), s166, rhs] using
      (show (360755994538149941 : ℕ) - 1019 * (322119059760 - 78149) = 360427755295888332 by decide)
  have s168 : q168 2983842709 = 360100655855595634 := by
    have rhs : q167 (2983842709 / 1021) = 320371715106 := branch167
    simpa only [q168, if_neg (by decide : ¬ 2983842709 < 1042441), s167, rhs] using
      (show (360427755295888332 : ℕ) - 1021 * (320371715106 - 79168) = 360100655855595634 by decide)
  exact s168

#print axioms part05

end OMA.S_mo_212985.SixthRough


set_option maxRecDepth 160000
set_option maxHeartbeats 0

namespace OMA.S_mo_212985.SixthRough

open RoughRecursion FifthRough

private theorem branch168 : q168 2894124 = 313588655691 := by fourth_kernel_rfl
private theorem branch169 : q169 2888521 = 311913394130 := by fourth_kernel_rfl
private theorem branch170 : q170 2871840 = 307823632004 := by fourth_kernel_rfl
private theorem branch171 : q171 2844463 = 301539445448 := by fourth_kernel_rfl
private theorem branch172 : q172 2839051 = 299937602398 := by fourth_kernel_rfl
private theorem branch173 : q173 2812292 = 293725522685 := by fourth_kernel_rfl
private theorem branch174 : q174 2807001 = 292171160640 := by fourth_kernel_rfl
private theorem branch175 : q175 2791246 = 288443764640 := by fourth_kernel_rfl
private theorem branch176 : q176 2745025 = 278476931786 := by fourth_kernel_rfl
private theorem branch177 : q177 2734961 = 276060798921 := by fourth_kernel_rfl
private theorem branch178 : q178 2729956 = 274718598750 := by fourth_kernel_rfl
private theorem branch179 : q179 2720002 = 272363148743 := by fourth_kernel_rfl
private theorem branch180 : q180 2705206 = 268977680890 := by fourth_kernel_rfl
private theorem branch181 : q181 2690570 = 265675438039 := by fourth_kernel_rfl
private theorem branch182 : q182 2671300 = 261463467261 := by fourth_kernel_rfl
private theorem branch183 : q183 2657028 = 258372473150 := by fourth_kernel_rfl
private theorem branch184 : q184 2642907 = 255247896836 := by fourth_kernel_rfl
private theorem branch185 : q185 2592391 = 245207203966 := by fourth_kernel_rfl
private theorem branch186 : q186 2587894 = 244071357883 := by fourth_kernel_rfl
private theorem branch187 : q187 2565642 = 239464761484 := by fourth_kernel_rfl
private theorem branch188 : q188 2548115 = 235903280824 := by fourth_kernel_rfl
private theorem branch189 : q189 2526539 = 231679015540 := by fourth_kernel_rfl
private theorem branch190 : q190 2513768 = 229078302791 := by fourth_kernel_rfl
private theorem branch191 : q191 2501125 = 226504775443 := by fourth_kernel_rfl
private theorem branch192 : q192 2484465 = 223229772213 := by fourth_kernel_rfl
private theorem branch193 : q193 2459886 = 218644897210 := by fourth_kernel_rfl
private theorem branch194 : q194 2451801 = 216941749812 := by fourth_kernel_rfl
private theorem branch195 : q195 2439773 = 214580290221 := by fourth_kernel_rfl

theorem part06 (s168 : q168 2983842709 = 360100655855595634) :
    q196 2983842709 = 351914660283081729 := by
  have s169 : q169 2983842709 = 359777346034253072 := by
    have rhs : q168 (2983842709 / 1031) = 313588655691 := branch168
    simpa only [q169, if_neg (by decide : ¬ 2983842709 < 1062961), s168, rhs] using
      (show (360100655855595634 : ℕ) - 1031 * (313588655691 - 80189) = 359777346034253072 by decide)
  have s170 : q170 2983842709 = 359455139582017042 := by
    have rhs : q169 (2983842709 / 1033) = 311913394130 := branch169
    simpa only [q170, if_neg (by decide : ¬ 2983842709 < 1067089), s169, rhs] using
      (show (359777346034253072 : ℕ) - 1033 * (311913394130 - 81220) = 359455139582017042 by decide)
  have s171 : q171 2983842709 = 359135310913825753 := by
    have rhs : q170 (2983842709 / 1039) = 307823632004 := branch170
    simpa only [q171, if_neg (by decide : ¬ 2983842709 < 1079521), s170, rhs] using
      (show (359455139582017042 : ℕ) - 1039 * (307823632004 - 82253) = 359135310913825753 by decide)
  have s172 : q172 2983842709 = 358818996122924109 := by
    have rhs : q171 (2983842709 / 1049) = 301539445448 := branch171
    simpa only [q172, if_neg (by decide : ¬ 2983842709 < 1100401), s171, rhs] using
      (show (359135310913825753 : ℕ) - 1049 * (301539445448 - 83292) = 358818996122924109 by decide)
  have s173 : q173 2983842709 = 358503761791446202 := by
    have rhs : q172 (2983842709 / 1051) = 299937602398 := branch172
    simpa only [q173, if_neg (by decide : ¬ 2983842709 < 1104601), s172, rhs] using
      (show (358818996122924109 : ℕ) - 1051 * (299937602398 - 84341) = 358503761791446202 by decide)
  have s174 : q174 2983842709 = 358192119102478329 := by
    have rhs : q173 (2983842709 / 1061) = 293725522685 := branch173
    simpa only [q174, if_neg (by decide : ¬ 2983842709 < 1125721), s173, rhs] using
      (show (358503761791446202 : ℕ) - 1061 * (293725522685 - 85392) = 358192119102478329 by decide)
  have s175 : q175 2983842709 = 357881541250617548 := by
    have rhs : q174 (2983842709 / 1063) = 292171160640 := branch174
    simpa only [q175, if_neg (by decide : ¬ 2983842709 < 1129969), s174, rhs] using
      (show (358192119102478329 : ℕ) - 1063 * (292171160640 - 86453) = 357881541250617548 by decide)
  have s176 : q176 2983842709 = 357573194959771992 := by
    have rhs : q175 (2983842709 / 1069) = 288443764640 := branch175
    simpa only [q176, if_neg (by decide : ¬ 2983842709 < 1142761), s175, rhs] using
      (show (357881541250617548 : ℕ) - 1069 * (288443764640 - 87516) = 357573194959771992 by decide)
  have s177 : q177 2983842709 = 357270490631212505 := by
    have rhs : q176 (2983842709 / 1087) = 278476931786 := branch176
    simpa only [q177, if_neg (by decide : ¬ 2983842709 < 1181569), s176, rhs] using
      (show (357573194959771992 : ℕ) - 1087 * (278476931786 - 88585) = 357270490631212505 by decide)
  have s178 : q178 2983842709 = 356969308397421846 := by
    have rhs : q177 (2983842709 / 1091) = 276060798921 := branch177
    simpa only [q178, if_neg (by decide : ¬ 2983842709 < 1190281), s177, rhs] using
      (show (357270490631212505 : ℕ) - 1091 * (276060798921 - 89672) = 356969308397421846 by decide)
  have s179 : q179 2983842709 = 356669041068192055 := by
    have rhs : q178 (2983842709 / 1093) = 274718598750 := branch178
    simpa only [q179, if_neg (by decide : ¬ 2983842709 < 1194649), s178, rhs] using
      (show (356969308397421846 : ℕ) - 1093 * (274718598750 - 90763) = 356669041068192055 by decide)
  have s180 : q180 2983842709 = 356370258794787016 := by
    have rhs : q179 (2983842709 / 1097) = 272363148743 := branch179
    simpa only [q180, if_neg (by decide : ¬ 2983842709 < 1203409), s179, rhs] using
      (show (356669041068192055 : ℕ) - 1097 * (272363148743 - 91856) = 356370258794787016 by decide)
  have s181 : q181 2983842709 = 356073576515292505 := by
    have rhs : q180 (2983842709 / 1103) = 268977680890 := branch180
    simpa only [q181, if_neg (by decide : ¬ 2983842709 < 1216609), s180, rhs] using
      (show (356370258794787016 : ℕ) - 1103 * (268977680890 - 92953) = 356073576515292505 by decide)
  have s182 : q182 2983842709 = 355778942558815358 := by
    have rhs : q181 (2983842709 / 1109) = 265675438039 := branch181
    simpa only [q182, if_neg (by decide : ¬ 2983842709 < 1229881), s181, rhs] using
      (show (356073576515292505 : ℕ) - 1109 * (265675438039 - 94056) = 355778942558815358 by decide)
  have s183 : q183 2983842709 = 355486887972184126 := by
    have rhs : q182 (2983842709 / 1117) = 261463467261 := branch182
    simpa only [q183, if_neg (by decide : ¬ 2983842709 < 1247689), s182, rhs] using
      (show (355778942558815358 : ℕ) - 1117 * (261463467261 - 95165) = 355486887972184126 by decide)
  have s184 : q184 2983842709 = 355196735792961362 := by
    have rhs : q183 (2983842709 / 1123) = 258372473150 := branch183
    simpa only [q184, if_neg (by decide : ¬ 2983842709 < 1261129), s183, rhs] using
      (show (355486887972184126 : ℕ) - 1123 * (258372473150 - 96282) = 355196735792961362 by decide)
  have s185 : q185 2983842709 = 354908561027403763 := by
    have rhs : q184 (2983842709 / 1129) = 255247896836 := branch184
    simpa only [q185, if_neg (by decide : ¬ 2983842709 < 1274641), s184, rhs] using
      (show (355196735792961362 : ℕ) - 1129 * (255247896836 - 97405) = 354908561027403763 by decide)
  have s186 : q186 2983842709 = 354626327649051531 := by
    have rhs : q185 (2983842709 / 1151) = 245207203966 := branch185
    simpa only [q186, if_neg (by decide : ¬ 2983842709 < 1324801), s185, rhs] using
      (show (354908561027403763 : ℕ) - 1151 * (245207203966 - 98534) = 354626327649051531 by decide)
  have s187 : q187 2983842709 = 354344913488349237 := by
    have rhs : q186 (2983842709 / 1153) = 244071357883 := branch186
    simpa only [q187, if_neg (by decide : ¬ 2983842709 < 1329409), s186, rhs] using
      (show (354626327649051531 : ℕ) - 1153 * (244071357883 - 99685) = 354344913488349237 by decide)
  have s188 : q188 2983842709 = 354066416088017939 := by
    have rhs : q187 (2983842709 / 1163) = 239464761484 := branch187
    simpa only [q188, if_neg (by decide : ¬ 2983842709 < 1352569), s187, rhs] using
      (show (354344913488349237 : ℕ) - 1163 * (239464761484 - 100838) = 354066416088017939 by decide)
  have s189 : q189 2983842709 = 353790173465616206 := by
    have rhs : q188 (2983842709 / 1171) = 235903280824 := branch188
    simpa only [q189, if_neg (by decide : ¬ 2983842709 < 1371241), s188, rhs] using
      (show (354066416088017939 : ℕ) - 1171 * (235903280824 - 102001) = 353790173465616206 by decide)
  have s190 : q190 2983842709 = 353516560670109598 := by
    have rhs : q189 (2983842709 / 1181) = 231679015540 := branch189
    simpa only [q190, if_neg (by decide : ¬ 2983842709 < 1394761), s189, rhs] using
      (show (353790173465616206 : ℕ) - 1181 * (231679015540 - 103172) = 353516560670109598 by decide)
  have s191 : q191 2983842709 = 353244644848563692 := by
    have rhs : q190 (2983842709 / 1187) = 229078302791 := branch190
    simpa only [q191, if_neg (by decide : ¬ 2983842709 < 1408969), s190, rhs] using
      (show (353516560670109598 : ℕ) - 1187 * (229078302791 - 104353) = 353244644848563692 by decide)
  have s192 : q192 2983842709 = 352974424777369413 := by
    have rhs : q191 (2983842709 / 1193) = 226504775443 := branch191
    simpa only [q192, if_neg (by decide : ¬ 2983842709 < 1423249), s191, rhs] using
      (show (353244644848563692 : ℕ) - 1193 * (226504775443 - 105540) = 352974424777369413 by decide)
  have s193 : q193 2983842709 = 352706325949127933 := by
    have rhs : q192 (2983842709 / 1201) = 223229772213 := branch192
    simpa only [q193, if_neg (by decide : ¬ 2983842709 < 1442401), s192, rhs] using
      (show (352974424777369413 : ℕ) - 1201 * (223229772213 - 106733) = 352706325949127933 by decide)
  have s194 : q194 2983842709 = 352441109819736145 := by
    have rhs : q193 (2983842709 / 1213) = 218644897210 := branch193
    simpa only [q194, if_neg (by decide : ¬ 2983842709 < 1471369), s193, rhs] using
      (show (352706325949127933 : ℕ) - 1213 * (218644897210 - 107934) = 352441109819736145 by decide)
  have s195 : q195 2983842709 = 352177091843046840 := by
    have rhs : q194 (2983842709 / 1217) = 216941749812 := branch194
    simpa only [q195, if_neg (by decide : ¬ 2983842709 < 1481089), s194, rhs] using
      (show (352441109819736145 : ℕ) - 1217 * (216941749812 - 109147) = 352177091843046840 by decide)
  have s196 : q196 2983842709 = 351914660283081729 := by
    have rhs : q195 (2983842709 / 1223) = 214580290221 := branch195
    simpa only [q196, if_neg (by decide : ¬ 2983842709 < 1495729), s195, rhs] using
      (show (352177091843046840 : ℕ) - 1223 * (214580290221 - 110364) = 351914660283081729 by decide)
  exact s196

#print axioms part06

end OMA.S_mo_212985.SixthRough


set_option maxRecDepth 160000
set_option maxHeartbeats 0

namespace OMA.S_mo_212985.SixthRough

open RoughRecursion FifthRough

private theorem branch196 : q196 2427862 = 212346684665 := by fourth_kernel_rfl
private theorem branch197 : q197 2423917 = 211473871546 := by fourth_kernel_rfl
private theorem branch198 : q198 2412160 = 209187575816 := by fourth_kernel_rfl
private theorem branch199 : q199 2388985 = 205039920767 := by fourth_kernel_rfl
private theorem branch200 : q200 2370010 = 201630928649 := by fourth_kernel_rfl
private theorem branch201 : q201 2336603 = 195876043716 := by fourth_kernel_rfl
private theorem branch202 : q202 2332949 = 195075169419 := by fourth_kernel_rfl
private theorem branch203 : q203 2325676 = 193715900910 := by fourth_kernel_rfl
private theorem branch204 : q204 2314850 = 191831174067 := by fourth_kernel_rfl
private theorem branch205 : q205 2311264 = 191132491417 := by fourth_kernel_rfl
private theorem branch206 : q206 2300572 = 189228664612 := by fourth_kernel_rfl
private theorem branch207 : q207 2293499 = 187936862679 := by fourth_kernel_rfl
private theorem branch208 : q208 2289979 = 187240335169 := by fourth_kernel_rfl
private theorem branch209 : q209 2282970 = 185988695836 := by fourth_kernel_rfl
private theorem branch210 : q210 2262200 = 182513918812 := by fourth_kernel_rfl
private theorem branch211 : q211 2258775 = 181867259564 := by fourth_kernel_rfl
private theorem branch212 : q212 2248562 = 180121648724 := by fourth_kernel_rfl
private theorem branch213 : q213 2192389 = 171282552701 := by fourth_kernel_rfl
private theorem branch214 : q214 2182767 = 169733080712 := by fourth_kernel_rfl
private theorem branch215 : q215 2173228 = 168246117311 := by fourth_kernel_rfl
private theorem branch216 : q216 2160639 = 166295463109 := by fourth_kernel_rfl
private theorem branch217 : q217 2132839 = 162019612054 := by fourth_kernel_rfl
private theorem branch218 : q218 2117702 = 159749244389 := by fourth_kernel_rfl
private theorem branch219 : q219 2096867 = 156618721663 := by fourth_kernel_rfl
private theorem branch220 : q220 2090989 = 155775298674 := by fourth_kernel_rfl
private theorem branch221 : q221 2088063 = 155334672355 := by fourth_kernel_rfl
private theorem branch222 : q222 2082234 = 154475721313 := by fourth_kernel_rfl
private theorem branch223 : q223 2073552 = 153260160468 := by fourth_kernel_rfl

theorem part07 (s196 : q196 2983842709 = 351914660283081729) :
    q224 2983842709 = 345198871058718268 := by
  have s197 : q197 2983842709 = 351653686344768867 := by
    have rhs : q196 (2983842709 / 1229) = 212346684665 := branch196
    simpa only [q197, if_neg (by decide : ¬ 2983842709 < 1510441), s196, rhs] using
      (show (351914660283081729 : ℕ) - 1229 * (212346684665 - 111587) = 351653686344768867 by decide)
  have s198 : q198 2983842709 = 351393362147772237 := by
    have rhs : q197 (2983842709 / 1231) = 211473871546 := branch197
    simpa only [q198, if_neg (by decide : ¬ 2983842709 < 1515361), s197, rhs] using
      (show (351653686344768867 : ℕ) - 1231 * (211473871546 - 112816) = 351393362147772237 by decide)
  have s199 : q199 2983842709 = 351134597257563984 := by
    have rhs : q198 (2983842709 / 1237) = 209187575816 := branch198
    simpa only [q199, if_neg (by decide : ¬ 2983842709 < 1530169), s198, rhs] using
      (show (351393362147772237 : ℕ) - 1237 * (209187575816 - 114047) = 351134597257563984 by decide)
  have s200 : q200 2983842709 = 350878502540515717 := by
    have rhs : q199 (2983842709 / 1249) = 205039920767 := branch199
    simpa only [q200, if_neg (by decide : ¬ 2983842709 < 1560001), s199, rhs] using
      (show (351134597257563984 : ℕ) - 1249 * (205039920767 - 115284) = 350878502540515717 by decide)
  have s201 : q201 2983842709 = 350624649348061673 := by
    have rhs : q200 (2983842709 / 1259) = 201630928649 := branch200
    simpa only [q201, if_neg (by decide : ¬ 2983842709 < 1585081), s200, rhs] using
      (show (350878502540515717 : ℕ) - 1259 * (201630928649 - 116533) = 350624649348061673 by decide)
  have s202 : q202 2983842709 = 350374515790656725 := by
    have rhs : q201 (2983842709 / 1277) = 195876043716 := branch201
    simpa only [q202, if_neg (by decide : ¬ 2983842709 < 1630729), s201, rhs] using
      (show (350624649348061673 : ℕ) - 1277 * (195876043716 - 117792) = 350374515790656725 by decide)
  have s203 : q203 2983842709 = 350125014801259075 := by
    have rhs : q202 (2983842709 / 1279) = 195075169419 := branch202
    simpa only [q203, if_neg (by decide : ¬ 2983842709 < 1635841), s202, rhs] using
      (show (350374515790656725 : ℕ) - 1279 * (195075169419 - 119069) = 350125014801259075 by decide)
  have s204 : q204 2983842709 = 349876477454798029 := by
    have rhs : q203 (2983842709 / 1283) = 193715900910 := branch203
    simpa only [q204, if_neg (by decide : ¬ 2983842709 < 1646089), s203, rhs] using
      (show (350125014801259075 : ℕ) - 1283 * (193715900910 - 120348) = 349876477454798029 by decide)
  have s205 : q205 2983842709 = 349629207228208025 := by
    have rhs : q204 (2983842709 / 1289) = 191831174067 := branch204
    simpa only [q205, if_neg (by decide : ¬ 2983842709 < 1661521), s204, rhs] using
      (show (349876477454798029 : ℕ) - 1289 * (191831174067 - 121631) = 349629207228208025 by decide)
  have s206 : q206 2983842709 = 349382455340478398 := by
    have rhs : q205 (2983842709 / 1291) = 191132491417 := branch205
    simpa only [q206, if_neg (by decide : ¬ 2983842709 < 1666681), s205, rhs] using
      (show (349629207228208025 : ℕ) - 1291 * (191132491417 - 122920) = 349382455340478398 by decide)
  have s207 : q207 2983842709 = 349137025923578301 := by
    have rhs : q206 (2983842709 / 1297) = 189228664612 := branch206
    simpa only [q207, if_neg (by decide : ¬ 2983842709 < 1682209), s206, rhs] using
      (show (349382455340478398 : ℕ) - 1297 * (189228664612 - 124211) = 349137025923578301 by decide)
  have s208 : q208 2983842709 = 348892520228518830 := by
    have rhs : q207 (2983842709 / 1301) = 187936862679 := branch207
    simpa only [q208, if_neg (by decide : ¬ 2983842709 < 1692601), s207, rhs] using
      (show (349137025923578301 : ℕ) - 1301 * (187936862679 - 125508) = 348892520228518830 by decide)
  have s209 : q209 2983842709 = 348648546237025750 := by
    have rhs : q208 (2983842709 / 1303) = 187240335169 := branch208
    simpa only [q209, if_neg (by decide : ¬ 2983842709 < 1697809), s208, rhs] using
      (show (348892520228518830 : ℕ) - 1303 * (187240335169 - 126809) = 348648546237025750 by decide)
  have s210 : q210 2983842709 = 348405459179010482 := by
    have rhs : q209 (2983842709 / 1307) = 185988695836 := branch209
    simpa only [q210, if_neg (by decide : ¬ 2983842709 < 1708249), s209, rhs] using
      (show (348648546237025750 : ℕ) - 1307 * (185988695836 - 128112) = 348405459179010482 by decide)
  have s211 : q211 2983842709 = 348164723490801115 := by
    have rhs : q210 (2983842709 / 1319) = 182513918812 := branch210
    simpa only [q211, if_neg (by decide : ¬ 2983842709 < 1739761), s210, rhs] using
      (show (348405459179010482 : ℕ) - 1319 * (182513918812 - 129419) = 348164723490801115 by decide)
  have s212 : q212 2983842709 = 347924477013621969 := by
    have rhs : q211 (2983842709 / 1321) = 181867259564 := branch211
    simpa only [q212, if_neg (by decide : ¬ 2983842709 < 1745041), s211, rhs] using
      (show (348164723490801115 : ℕ) - 1321 * (181867259564 - 130738) = 347924477013621969 by decide)
  have s213 : q213 2983842709 = 347685455761007514 := by
    have rhs : q212 (2983842709 / 1327) = 180121648724 := branch212
    simpa only [q213, if_neg (by decide : ¬ 2983842709 < 1760929), s212, rhs] using
      (show (347924477013621969 : ℕ) - 1327 * (180121648724 - 132059) = 347685455761007514 by decide)
  have s214 : q214 2983842709 = 347452340388319799 := by
    have rhs : q213 (2983842709 / 1361) = 171282552701 := branch213
    simpa only [q214, if_neg (by decide : ¬ 2983842709 < 1852321), s213, rhs] using
      (show (347685455761007514 : ℕ) - 1361 * (171282552701 - 133386) = 347452340388319799 by decide)
  have s215 : q215 2983842709 = 347220315451185644 := by
    have rhs : q214 (2983842709 / 1367) = 169733080712 := branch214
    simpa only [q215, if_neg (by decide : ¬ 2983842709 < 1868689), s214, rhs] using
      (show (347452340388319799 : ℕ) - 1367 * (169733080712 - 134747) = 347220315451185644 by decide)
  have s216 : q216 2983842709 = 346989313719002163 := by
    have rhs : q215 (2983842709 / 1373) = 168246117311 := branch215
    simpa only [q216, if_neg (by decide : ¬ 2983842709 < 1885129), s215, rhs] using
      (show (347220315451185644 : ℕ) - 1373 * (168246117311 - 136114) = 346989313719002163 by decide)
  have s217 : q217 2983842709 = 346759659874318181 := by
    have rhs : q216 (2983842709 / 1381) = 166295463109 := branch216
    simpa only [q217, if_neg (by decide : ¬ 2983842709 < 1907161), s216, rhs] using
      (show (346989313719002163 : ℕ) - 1381 * (166295463109 - 137487) = 346759659874318181 by decide)
  have s218 : q218 2983842709 = 346532994631330967 := by
    have rhs : q217 (2983842709 / 1399) = 162019612054 := branch217
    simpa only [q218, if_neg (by decide : ¬ 2983842709 < 1957201), s217, rhs] using
      (show (346759659874318181 : ℕ) - 1399 * (162019612054 - 138868) = 346532994631330967 by decide)
  have s219 : q219 2983842709 = 346307908143623069 := by
    have rhs : q218 (2983842709 / 1409) = 159749244389 := branch218
    simpa only [q219, if_neg (by decide : ¬ 2983842709 < 1985281), s218, rhs] using
      (show (346532994631330967 : ℕ) - 1409 * (159749244389 - 140267) = 346307908143623069 by decide)
  have s220 : q220 2983842709 = 346085039904301568 := by
    have rhs : q219 (2983842709 / 1423) = 156618721663 := branch219
    simpa only [q220, if_neg (by decide : ¬ 2983842709 < 2024929), s219, rhs] using
      (show (346307908143623069 : ℕ) - 1423 * (156618721663 - 141676) = 346085039904301568 by decide)
  have s221 : q221 2983842709 = 345862748757296043 := by
    have rhs : q220 (2983842709 / 1427) = 155775298674 := branch220
    simpa only [q221, if_neg (by decide : ¬ 2983842709 < 2036329), s220, rhs] using
      (show (346085039904301568 : ℕ) - 1427 * (155775298674 - 143099) = 345862748757296043 by decide)
  have s222 : q222 2983842709 = 345640775717028402 := by
    have rhs : q221 (2983842709 / 1429) = 155334672355 := branch221
    simpa only [q222, if_neg (by decide : ¬ 2983842709 < 2042041), s221, rhs] using
      (show (345862748757296043 : ℕ) - 1429 * (155334672355 - 144526) = 345640775717028402 by decide)
  have s223 : q223 2983842709 = 345419412217540388 := by
    have rhs : q222 (2983842709 / 1433) = 154475721313 := branch222
    simpa only [q223, if_neg (by decide : ¬ 2983842709 < 2053489), s222, rhs] using
      (show (345640775717028402 : ℕ) - 1433 * (154475721313 - 145955) = 345419412217540388 by decide)
  have s224 : q224 2983842709 = 345198871058718268 := by
    have rhs : q223 (2983842709 / 1439) = 153260160468 := branch223
    simpa only [q224, if_neg (by decide : ¬ 2983842709 < 2070721), s223, rhs] using
      (show (345419412217540388 : ℕ) - 1439 * (153260160468 - 147388) = 345198871058718268 by decide)
  exact s224

#print axioms part07

end OMA.S_mo_212985.SixthRough
