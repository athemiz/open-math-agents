import FifthRoughCorrect
import FourthSemiprimeEval

namespace OMA.S_mo_212985.UpperTriangleLowerCut

open Progress FifthRough FourthMeissel BitSieve BitSieve.Certified.FourthCubeRows

set_option maxRecDepth 160000
set_option maxHeartbeats 0

private theorem branch0 : q0 (1123993716 / 11) = 1193258010983932 := by fourth_kernel_rfl
private theorem branch1 : q1 (1123993716 / 13) = 776676825184761 := by fourth_kernel_rfl
private theorem branch2 : q2 (1123993716 / 17) = 419244187254959 := by fourth_kernel_rfl
private theorem branch3 : q3 (1123993716 / 19) = 315884994446064 := by fourth_kernel_rfl
private theorem branch4 : q4 (1123993716 / 23) = 204220449165773 := by fourth_kernel_rfl
private theorem branch5 : q5 (1123993716 / 29) = 122872210382696 := by fourth_kernel_rfl
private theorem branch6 : q6 (1123993716 / 31) = 103821229245631 := by fourth_kernel_rfl
private theorem branch7 : q7 (1123993716 / 37) = 70528810185484 := by fourth_kernel_rfl
private theorem branch8 : q8 (1123993716 / 41) = 55886325600751 := by fourth_kernel_rfl
private theorem branch9 : q9 (1123993716 / 43) = 49569547734059 := by fourth_kernel_rfl
private theorem branch10 : q10 (1123993716 / 47) = 40526713674497 := by fourth_kernel_rfl
private theorem branch11 : q11 (1123993716 / 53) = 31191947777055 := by fourth_kernel_rfl
private theorem branch12 : q12 (1123993716 / 59) = 24694629345280 := by fourth_kernel_rfl
private theorem branch13 : q13 (1123993716 / 61) = 22708969817226 := by fourth_kernel_rfl
private theorem branch14 : q14 (1123993716 / 67) = 18513714071903 := by fourth_kernel_rfl
private theorem branch15 : q15 (1123993716 / 71) = 16238836211013 := by fourth_kernel_rfl
private theorem branch16 : q16 (1123993716 / 73) = 15143080307387 := by fourth_kernel_rfl
private theorem branch17 : q17 (1123993716 / 79) = 12752016044093 := by fourth_kernel_rfl
private theorem branch18 : q18 (1123993716 / 83) = 11405469374399 := by fourth_kernel_rfl
private theorem branch19 : q19 (1123993716 / 89) = 9799602585261 := by fourth_kernel_rfl
private theorem branch20 : q20 (1123993716 / 97) = 8157240062695 := by fourth_kernel_rfl
private theorem branch21 : q21 (1123993716 / 101) = 7446800353381 := by fourth_kernel_rfl
private theorem branch22 : q22 (1123993716 / 103) = 7090248085628 := by fourth_kernel_rfl
private theorem branch23 : q23 (1123993716 / 107) = 6507174295342 := by fourth_kernel_rfl
private theorem branch24 : q24 (1123993716 / 109) = 6213026383064 := by fourth_kernel_rfl
private theorem branch25 : q25 (1123993716 / 113) = 5729434433382 := by fourth_kernel_rfl
private theorem branch26 : q26 (1123993716 / 127) = 4498000067544 := by fourth_kernel_rfl
private theorem branch27 : q27 (1123993716 / 131) = 4195777401292 := by fourth_kernel_rfl
private theorem branch28 : q28 (1123993716 / 137) = 3808737882708 := by fourth_kernel_rfl
private theorem branch29 : q29 (1123993716 / 139) = 3674262368800 := by fourth_kernel_rfl
private theorem branch30 : q30 (1123993716 / 149) = 3176805640354 := by fourth_kernel_rfl
private theorem branch31 : q31 (1123993716 / 151) = 3073756384973 := by fourth_kernel_rfl
private theorem branch32 : q32 (1123993716 / 157) = 2826398553974 := by fourth_kernel_rfl
private theorem branch33 : q33 (1123993716 / 163) = 2606940548834 := by fourth_kernel_rfl
private theorem branch34 : q34 (1123993716 / 167) = 2469494596756 := by fourth_kernel_rfl
private theorem branch35 : q35 (1123993716 / 173) = 2288724963121 := by fourth_kernel_rfl
private theorem branch36 : q36 (1123993716 / 179) = 2126735069344 := by fourth_kernel_rfl
private theorem branch37 : q37 (1123993716 / 181) = 2069254667296 := by fourth_kernel_rfl
private theorem branch38 : q38 (1123993716 / 191) = 1848730010979 := by fourth_kernel_rfl
private theorem branch39 : q39 (1123993716 / 193) = 1801811202395 := by fourth_kernel_rfl
private theorem branch40 : q40 (1123993716 / 197) = 1720932462188 := by fourth_kernel_rfl
private theorem branch41 : q41 (1123993716 / 199) = 1678123658089 := by fourth_kernel_rfl
private theorem branch42 : q42 (1123993716 / 211) = 1485618071793 := by fourth_kernel_rfl
private theorem branch43 : q43 (1123993716 / 223) = 1323823098744 := by fourth_kernel_rfl
private theorem branch44 : q44 (1123993716 / 227) = 1271836600365 := by fourth_kernel_rfl
private theorem branch45 : q45 (1123993716 / 229) = 1244081949093 := by fourth_kernel_rfl
private theorem branch46 : q46 (1123993716 / 233) = 1196176985832 := by fourth_kernel_rfl
private theorem branch47 : q47 (1123993716 / 239) = 1131823662793 := by fourth_kernel_rfl
private theorem branch48 : q48 (1123993716 / 241) = 1108216430351 := by fourth_kernel_rfl
private theorem branch49 : q49 (1123993716 / 251) = 1017230323147 := by fourth_kernel_rfl
private theorem branch50 : q50 (1123993716 / 257) = 966007050487 := by fourth_kernel_rfl
private theorem branch51 : q51 (1123993716 / 263) = 918528459390 := by fourth_kernel_rfl
private theorem branch52 : q52 (1123993716 / 269) = 874260472155 := by fourth_kernel_rfl
private theorem branch53 : q53 (1123993716 / 271) = 857865332756 := by fourth_kernel_rfl
private theorem branch54 : q54 (1123993716 / 277) = 817676822681 := by fourth_kernel_rfl
private theorem branch55 : q55 (1123993716 / 281) = 791238860807 := by fourth_kernel_rfl
private theorem branch56 : q56 (1123993716 / 283) = 777042352532 := by fourth_kernel_rfl
private theorem branch57 : q57 (1123993716 / 293) = 721824370129 := by fourth_kernel_rfl
private theorem branch58 : q58 (1123993716 / 307) = 654532961748 := by fourth_kernel_rfl
private theorem branch59 : q59 (1123993716 / 311) = 635394838610 := by fourth_kernel_rfl
private theorem branch60 : q60 (1123993716 / 313) = 624911207569 := by fourth_kernel_rfl
private theorem branch61 : q61 (1123993716 / 317) = 606882797351 := by fourth_kernel_rfl
private theorem branch62 : q62 (1123993716 / 331) = 554430465710 := by fourth_kernel_rfl
private theorem branch63 : q63 (1123993716 / 337) = 532846905311 := by fourth_kernel_rfl
private theorem branch64 : q64 (1123993716 / 347) = 500632669296 := by fourth_kernel_rfl
private theorem branch65 : q65 (1123993716 / 349) = 493112050663 := by fourth_kernel_rfl
private theorem branch66 : q66 (1123993716 / 353) = 480190460864 := by fourth_kernel_rfl
private theorem branch67 : q67 (1123993716 / 359) = 462554101039 := by fourth_kernel_rfl
private theorem branch68 : q68 (1123993716 / 367) = 440877569517 := by fourth_kernel_rfl
private theorem branch69 : q69 (1123993716 / 373) = 425347626830 := by fourth_kernel_rfl
private theorem branch70 : q70 (1123993716 / 379) = 410483612559 := by fourth_kernel_rfl
private theorem branch71 : q71 (1123993716 / 383) = 400528393712 := by fourth_kernel_rfl
private theorem branch72 : q72 (1123993716 / 389) = 386937459560 := by fourth_kernel_rfl
private theorem branch73 : q73 (1123993716 / 397) = 370166239735 := by fourth_kernel_rfl
private theorem branch74 : q74 (1123993716 / 401) = 361496276596 := by fourth_kernel_rfl
private theorem branch75 : q75 (1123993716 / 409) = 346260755551 := by fourth_kernel_rfl
private theorem branch76 : q76 (1123993716 / 419) = 328717498760 := by fourth_kernel_rfl
private theorem branch77 : q77 (1123993716 / 421) = 324567201343 := by fourth_kernel_rfl
private theorem branch78 : q78 (1123993716 / 431) = 308544171265 := by fourth_kernel_rfl
private theorem branch79 : q79 (1123993716 / 433) = 304720342398 := by fourth_kernel_rfl
private theorem branch80 : q80 (1123993716 / 439) = 295368301931 := by fourth_kernel_rfl
private theorem branch81 : q81 (1123993716 / 443) = 289163305075 := by fourth_kernel_rfl
private theorem branch82 : q82 (1123993716 / 449) = 280514999496 := by fourth_kernel_rfl
private theorem branch83 : q83 (1123993716 / 457) = 269854104771 := by fourth_kernel_rfl
private theorem branch84 : q84 (1123993716 / 461) = 264331320658 := by fourth_kernel_rfl
private theorem branch85 : q85 (1123993716 / 463) = 261273022617 := by fourth_kernel_rfl
private theorem branch86 : q86 (1123993716 / 467) = 256007234369 := by fourth_kernel_rfl
private theorem branch87 : q87 (1123993716 / 479) = 242461364399 := by fourth_kernel_rfl
private theorem branch88 : q88 (1123993716 / 487) = 233831169125 := by fourth_kernel_rfl
private theorem branch89 : q89 (1123993716 / 491) = 229331131257 := by fourth_kernel_rfl
private theorem branch90 : q90 (1123993716 / 499) = 221257504292 := by fourth_kernel_rfl
private theorem branch91 : q91 (1123993716 / 503) = 217124375363 := by fourth_kernel_rfl
private theorem branch92 : q92 (1123993716 / 509) = 211361492464 := by fourth_kernel_rfl
private theorem branch93 : q93 (1123993716 / 521) = 201039092683 := by fourth_kernel_rfl
private theorem branch94 : q94 (1123993716 / 523) = 198921428890 := by fourth_kernel_rfl
private theorem branch95 : q95 (1123993716 / 541) = 185171848129 := by fourth_kernel_rfl
private theorem branch96 : q96 (1123993716 / 547) = 180589648987 := by fourth_kernel_rfl
private theorem branch97 : q97 (1123993716 / 557) = 173621873832 := by fourth_kernel_rfl
private theorem branch98 : q98 (1123993716 / 563) = 169370721033 := by fourth_kernel_rfl
private theorem branch99 : q99 (1123993716 / 569) = 165334172711 := by fourth_kernel_rfl
private theorem branch100 : q100 (1123993716 / 571) = 163763993324 := by fourth_kernel_rfl
private theorem branch101 : q101 (1123993716 / 577) = 159952604042 := by fourth_kernel_rfl
private theorem branch102 : q102 (1123993716 / 587) = 154055175579 := by fourth_kernel_rfl
private theorem branch103 : q103 (1123993716 / 593) = 150501223967 := by fourth_kernel_rfl
private theorem branch104 : q104 (1123993716 / 599) = 147092788364 := by fourth_kernel_rfl
private theorem branch105 : q105 (1123993716 / 601) = 145728293346 := by fourth_kernel_rfl
private theorem branch106 : q106 (1123993716 / 607) = 142417504378 := by fourth_kernel_rfl
private theorem branch107 : q107 (1123993716 / 613) = 139270597114 := by fourth_kernel_rfl
private theorem branch108 : q108 (1123993716 / 617) = 137048344842 := by fourth_kernel_rfl
private theorem branch109 : q109 (1123993716 / 619) = 135837324741 := by fourth_kernel_rfl
private theorem branch110 : q110 (1123993716 / 631) = 130307827091 := by fourth_kernel_rfl
private theorem branch111 : q111 (1123993716 / 641) = 125896639437 := by fourth_kernel_rfl
private theorem branch112 : q112 (1123993716 / 643) = 124762411874 := by fourth_kernel_rfl
private theorem branch113 : q113 (1123993716 / 647) = 122908321689 := by fourth_kernel_rfl
private theorem branch114 : q114 (1123993716 / 653) = 120376637429 := by fourth_kernel_rfl
private theorem branch115 : q115 (1123993716 / 659) = 117890861140 := by fourth_kernel_rfl
private theorem branch116 : q116 (1123993716 / 661) = 116896444573 := by fourth_kernel_rfl
private theorem branch117 : q117 (1123993716 / 673) = 112449193830 := by fourth_kernel_rfl
private theorem branch118 : q118 (1123993716 / 677) = 110818646762 := by fourth_kernel_rfl
private theorem branch119 : q119 (1123993716 / 683) = 108593932662 := by fourth_kernel_rfl
private theorem branch120 : q120 (1123993716 / 691) = 105810162846 := by fourth_kernel_rfl
private theorem branch121 : q121 (1123993716 / 701) = 102546578655 := by fourth_kernel_rfl
private theorem branch122 : q122 (1123993716 / 709) = 99998175213 := by fourth_kernel_rfl
private theorem branch123 : q123 (1123993716 / 719) = 96991023643 := by fourth_kernel_rfl
private theorem branch124 : q124 (1123993716 / 727) = 94632160192 := by fourth_kernel_rfl
private theorem branch125 : q125 (1123993716 / 733) = 92871271550 := by fourth_kernel_rfl
private theorem branch126 : q126 (1123993716 / 739) = 91203058522 := by fourth_kernel_rfl
private theorem branch127 : q127 (1123993716 / 743) = 90029245841 := by fourth_kernel_rfl
private theorem branch128 : q128 (1123993716 / 751) = 87890849419 := by fourth_kernel_rfl
private theorem branch129 : q129 (1123993716 / 757) = 86307533279 := by fourth_kernel_rfl
private theorem branch130 : q130 (1123993716 / 761) = 85203847184 := by fourth_kernel_rfl
private theorem branch131 : q131 (1123993716 / 769) = 83265341395 := by fourth_kernel_rfl
private theorem branch132 : q132 (1123993716 / 773) = 82234712075 := by fourth_kernel_rfl
private theorem branch133 : q133 (1123993716 / 787) = 79131452983 := by fourth_kernel_rfl
private theorem branch134 : q134 (1123993716 / 797) = 76993427862 := by fourth_kernel_rfl
private theorem branch135 : q135 (1123993716 / 809) = 74551568908 := by fourth_kernel_rfl
private theorem branch136 : q136 (1123993716 / 811) = 74059943441 := by fourth_kernel_rfl
private theorem branch137 : q137 (1123993716 / 821) = 72113855521 := by fourth_kernel_rfl
private theorem branch138 : q138 (1123993716 / 823) = 71628390145 := by fourth_kernel_rfl
private theorem branch139 : q139 (1123993716 / 827) = 70808138469 := by fourth_kernel_rfl
private theorem branch140 : q140 (1123993716 / 829) = 70344844909 := by fourth_kernel_rfl
private theorem branch141 : q141 (1123993716 / 839) = 68546168643 := by fourth_kernel_rfl
private theorem branch142 : q142 (1123993716 / 853) = 66199405700 := by fourth_kernel_rfl
private theorem branch143 : q143 (1123993716 / 857) = 65491033891 := by fourth_kernel_rfl
private theorem branch144 : q144 (1123993716 / 859) = 65072010644 := by fourth_kernel_rfl
private theorem branch145 : q145 (1123993716 / 863) = 64390929876 := by fourth_kernel_rfl
private theorem branch146 : q146 (1123993716 / 877) = 62245924251 := by fourth_kernel_rfl
private theorem branch147 : q147 (1123993716 / 881) = 61606064376 := by fourth_kernel_rfl
private theorem branch148 : q148 (1123993716 / 883) = 61264145270 := by fourth_kernel_rfl
private theorem branch149 : q149 (1123993716 / 887) = 60631589533 := by fourth_kernel_rfl
private theorem branch150 : q150 (1123993716 / 907) = 57882541742 := by fourth_kernel_rfl
private theorem branch151 : q151 (1123993716 / 911) = 57333758793 := by fourth_kernel_rfl
private theorem branch152 : q152 (1123993716 / 919) = 56286328206 := by fourth_kernel_rfl
private theorem branch153 : q153 (1123993716 / 929) = 55007946222 := by fourth_kernel_rfl
private theorem branch154 : q154 (1123993716 / 937) = 54053505618 := by fourth_kernel_rfl
private theorem branch155 : q155 (1123993716 / 941) = 53558925044 := by fourth_kernel_rfl
private theorem branch156 : q156 (1123993716 / 947) = 52824496781 := by fourth_kernel_rfl
private theorem branch157 : q157 (1123993716 / 953) = 52115123714 := by fourth_kernel_rfl
private theorem branch158 : q158 (1123993716 / 967) = 50564385257 := by fourth_kernel_rfl
private theorem branch159 : q159 (1123993716 / 971) = 50108029936 := by fourth_kernel_rfl
private theorem branch160 : q160 (1123993716 / 977) = 49459610331 := by fourth_kernel_rfl
private theorem branch161 : q161 (1123993716 / 983) = 48851257310 := by fourth_kernel_rfl
private theorem branch162 : q162 (1123993716 / 991) = 48066721247 := by fourth_kernel_rfl
private theorem branch163 : q163 (1123993716 / 997) = 47459041644 := by fourth_kernel_rfl
private theorem branch164 : q164 (1123993716 / 1009) = 46355363628 := by fourth_kernel_rfl
private theorem branch165 : q165 (1123993716 / 1013) = 45968167199 := by fourth_kernel_rfl
private theorem branch166 : q166 (1123993716 / 1019) = 45415577725 := by fourth_kernel_rfl
private theorem branch167 : q167 (1123993716 / 1021) = 45225315008 := by fourth_kernel_rfl
private theorem branch168 : q168 (1123993716 / 1031) = 44344832230 := by fourth_kernel_rfl
private theorem branch169 : q169 (1123993716 / 1033) = 44189171281 := by fourth_kernel_rfl
private theorem branch170 : q170 (1123993716 / 1039) = 43705302751 := by fourth_kernel_rfl
private theorem branch171 : q171 (1123993716 / 1049) = 42897722079 := by fourth_kernel_rfl
private theorem branch172 : q172 (1123993716 / 1051) = 42728589669 := by fourth_kernel_rfl
private theorem branch173 : q173 (1123993716 / 1061) = 41970679295 := by fourth_kernel_rfl
private theorem branch174 : q174 (1123993716 / 1063) = 41812977390 := by fourth_kernel_rfl
private theorem branch175 : q175 (1123993716 / 1069) = 41372244066 := by fourth_kernel_rfl
private theorem branch176 : q176 (1123993716 / 1087) = 40080351651 := by fourth_kernel_rfl
private theorem branch177 : q177 (1123993716 / 1091) = 39807848875 := by fourth_kernel_rfl
private theorem branch178 : q178 (1123993716 / 1093) = 39668885846 := by fourth_kernel_rfl
private theorem branch179 : q179 (1123993716 / 1097) = 39380446899 := by fourth_kernel_rfl
private theorem branch180 : q180 (1123993716 / 1103) = 38963574525 := by fourth_kernel_rfl

private theorem sifted : LegendreSieve.S 1123993716 1104 = 50716071600434999 := by
  have state0 : q0 1123993716 = 144384213709086767 := by fourth_kernel_rfl
  have state1 : q1 1123993716 = 131258375588263702 := by
    simp only [q1, if_neg (by decide : ¬ 1123993716 < 121), state0, branch0]
  have state2 : q2 1123993716 = 121161576860862173 := by
    simp only [q2, if_neg (by decide : ¬ 1123993716 < 169), state1, branch1]
  have state3 : q3 1123993716 = 114034425677528567 := by
    simp only [q3, if_neg (by decide : ¬ 1123993716 < 289), state2, branch2]
  have state4 : q4 1123993716 = 108032610783054453 := by
    simp only [q4, if_neg (by decide : ¬ 1123993716 < 361), state3, branch3]
  have state5 : q5 1123993716 = 103335540452243445 := by
    simp only [q5, if_neg (by decide : ¬ 1123993716 < 529), state4, branch4]
  have state6 : q6 1123993716 = 99772246351148161 := by
    simp only [q6, if_neg (by decide : ¬ 1123993716 < 841), state5, branch5]
  have state7 : q7 1123993716 = 96553788244537599 := by
    simp only [q7, if_neg (by decide : ¬ 1123993716 < 961), state6, branch6]
  have state8 : q8 1123993716 = 93944222267680611 := by
    simp only [q8, if_neg (by decide : ¬ 1123993716 < 1369), state7, branch7]
  have state9 : q9 1123993716 = 91652882918057897 := by
    simp only [q9, if_neg (by decide : ¬ 1123993716 < 1681), state8, branch8]
  have state10 : q10 1123993716 = 89521392365503594 := by
    simp only [q10, if_neg (by decide : ¬ 1123993716 < 1849), state9, branch9]
  have state11 : q11 1123993716 = 87616636822815442 := by
    simp only [q11, if_neg (by decide : ¬ 1123993716 < 2209), state10, branch10]
  have state12 : q12 1123993716 = 85963463590648911 := by
    simp only [q12, if_neg (by decide : ¬ 1123993716 < 2809), state11, branch11]
  have state13 : q13 1123993716 = 84506480459299870 := by
    simp only [q13, if_neg (by decide : ¬ 1123993716 < 3481), state12, branch12]
  have state14 : q14 1123993716 = 83121233300475924 := by
    simp only [q14, if_neg (by decide : ¬ 1123993716 < 3721), state13, branch13]
  have state15 : q15 1123993716 = 81880814457691990 := by
    simp only [q15, if_neg (by decide : ¬ 1123993716 < 4489), state14, branch14]
  have state16 : q16 1123993716 = 80727857086750395 := by
    simp only [q16, if_neg (by decide : ¬ 1123993716 < 5041), state15, branch15]
  have state17 : q17 1123993716 = 79622412224357791 := by
    simp only [q17, if_neg (by decide : ¬ 1123993716 < 5329), state16, branch16]
  have state18 : q18 1123993716 = 78615002956930692 := by
    simp only [q18, if_neg (by decide : ¬ 1123993716 < 6241), state17, branch17]
  have state19 : q19 1123993716 = 77668348998921228 := by
    simp only [q19, if_neg (by decide : ¬ 1123993716 < 6889), state18, branch18]
  have state20 : q20 1123993716 = 76796184368910785 := by
    simp only [q20, if_neg (by decide : ¬ 1123993716 < 7921), state19, branch19]
  have state21 : q21 1123993716 = 76004932082922781 := by
    simp only [q21, if_neg (by decide : ¬ 1123993716 < 9409), state20, branch20]
  have state22 : q22 1123993716 = 75252805247338360 := by
    simp only [q22, if_neg (by decide : ¬ 1123993716 < 10201), state21, branch21]
  have state23 : q23 1123993716 = 74522509694638259 := by
    simp only [q23, if_neg (by decide : ¬ 1123993716 < 10609), state22, branch22]
  have state24 : q24 1123993716 = 73826242045171913 := by
    simp only [q24, if_neg (by decide : ¬ 1123993716 < 11449), state23, branch23]
  have state25 : q25 1123993716 = 73149022169567376 := by
    simp only [q25, if_neg (by decide : ¬ 1123993716 < 11881), state24, branch24]
  have state26 : q26 1123993716 = 72501596078762450 := by
    simp only [q26, if_neg (by decide : ¬ 1123993716 < 12769), state25, branch25]
  have state27 : q27 1123993716 = 71930350070386673 := by
    simp only [q27, if_neg (by decide : ¬ 1123993716 < 16129), state26, branch26]
  have state28 : q28 1123993716 = 71380703231042741 := by
    simp only [q28, if_neg (by decide : ¬ 1123993716 < 17161), state27, branch27]
  have state29 : q29 1123993716 = 70858906141365332 := by
    simp only [q29, if_neg (by decide : ¬ 1123993716 < 18769), state28, branch28]
  have state30 : q30 1123993716 = 70348183672378464 := by
    simp only [q30, if_neg (by decide : ¬ 1123993716 < 19321), state29, branch29]
  have state31 : q31 1123993716 = 69874839632282641 := by
    simp only [q31, if_neg (by decide : ¬ 1123993716 < 22201), state30, branch30]
  have state32 : q32 1123993716 = 69410702418495394 := by
    simp only [q32, if_neg (by decide : ¬ 1123993716 < 22801), state31, branch31]
  have state33 : q33 1123993716 = 68966957845902515 := by
    simp only [q33, if_neg (by decide : ¬ 1123993716 < 24649), state32, branch32]
  have state34 : q34 1123993716 = 68542026536863765 := by
    simp only [q34, if_neg (by decide : ¬ 1123993716 < 26569), state33, branch33]
  have state35 : q35 1123993716 = 68129620939664262 := by
    simp only [q35, if_neg (by decide : ¬ 1123993716 < 27889), state34, branch34]
  have state36 : q36 1123993716 = 67733671521548451 := by
    simp only [q36, if_neg (by decide : ¬ 1123993716 < 29929), state35, branch35]
  have state37 : q37 1123993716 = 67352985944688448 := by
    simp only [q37, if_neg (by decide : ¬ 1123993716 < 32041), state36, branch36]
  have state38 : q38 1123993716 = 66978450850499018 := by
    simp only [q38, if_neg (by decide : ¬ 1123993716 < 32761), state37, branch37]
  have state39 : q39 1123993716 = 66625343419060406 := by
    simp only [q39, if_neg (by decide : ¬ 1123993716 < 36481), state38, branch38]
  have state40 : q40 1123993716 = 66277593857700305 := by
    simp only [q40, if_neg (by decide : ¬ 1123993716 < 37249), state39, branch39]
  have state41 : q41 1123993716 = 65938570163403976 := by
    simp only [q41, if_neg (by decide : ¬ 1123993716 < 38809), state40, branch40]
  have state42 : q42 1123993716 = 65604623556245837 := by
    simp only [q42, if_neg (by decide : ¬ 1123993716 < 39601), state41, branch41]
  have state43 : q43 1123993716 = 65291158143989411 := by
    simp only [q43, if_neg (by decide : ¬ 1123993716 < 44521), state42, branch42]
  have state44 : q44 1123993716 = 64995945593959173 := by
    simp only [q44, if_neg (by decide : ¬ 1123993716 < 49729), state43, branch43]
  have state45 : q45 1123993716 = 64707238686734365 := by
    simp only [q45, if_neg (by decide : ¬ 1123993716 < 51529), state44, branch44]
  have state46 : q46 1123993716 = 64422343921511420 := by
    simp only [q46, if_neg (by decide : ¬ 1123993716 < 52441), state45, branch45]
  have state47 : q47 1123993716 = 64143634685004825 := by
    simp only [q47, if_neg (by decide : ¬ 1123993716 < 54289), state46, branch46]
  have state48 : q48 1123993716 = 63873128830875948 := by
    simp only [q48, if_neg (by decide : ¬ 1123993716 < 57121), state47, branch47]
  have state49 : q49 1123993716 = 63606048672508306 := by
    simp only [q49, if_neg (by decide : ¬ 1123993716 < 58081), state48, branch48]
  have state50 : q50 1123993716 = 63350723862861739 := by
    simp only [q50, if_neg (by decide : ¬ 1123993716 < 63001), state49, branch49]
  have state51 : q51 1123993716 = 63102460052449397 := by
    simp only [q51, if_neg (by decide : ¬ 1123993716 < 66049), state50, branch50]
  have state52 : q52 1123993716 = 62860887069296721 := by
    simp only [q52, if_neg (by decide : ¬ 1123993716 < 69169), state51, branch51]
  have state53 : q53 1123993716 = 62625711004062695 := by
    simp only [q53, if_neg (by decide : ¬ 1123993716 < 72361), state52, branch52]
  have state54 : q54 1123993716 = 62393229500747589 := by
    simp only [q54, if_neg (by decide : ¬ 1123993716 < 73441), state53, branch53]
  have state55 : q55 1123993716 = 62166733022843009 := by
    simp only [q55, if_neg (by decide : ¬ 1123993716 < 76729), state54, branch54]
  have state56 : q56 1123993716 = 61944394905040700 := by
    simp only [q56, if_neg (by decide : ¬ 1123993716 < 78961), state55, branch55]
  have state57 : q57 1123993716 = 61724491921452961 := by
    simp only [q57, if_neg (by decide : ¬ 1123993716 < 80089), state56, branch56]
  have state58 : q58 1123993716 = 61512997383343890 := by
    simp only [q58, if_neg (by decide : ¬ 1123993716 < 85849), state57, branch57]
  have state59 : q59 1123993716 = 61312055766627679 := by
    simp only [q59, if_neg (by decide : ¬ 1123993716 < 94249), state58, branch58]
  have state60 : q60 1123993716 = 61114447974488971 := by
    simp only [q60, if_neg (by decide : ¬ 1123993716 < 96721), state59, branch59]
  have state61 : q61 1123993716 = 60918850769303383 := by
    simp only [q61, if_neg (by decide : ¬ 1123993716 < 97969), state60, branch60]
  have state62 : q62 1123993716 = 60726468925461418 := by
    simp only [q62, if_neg (by decide : ¬ 1123993716 < 100489), state61, branch61]
  have state63 : q63 1123993716 = 60542952444463521 := by
    simp only [q63, if_neg (by decide : ¬ 1123993716 < 109561), state62, branch62]
  have state64 : q64 1123993716 = 60363383040694512 := by
    simp only [q64, if_neg (by decide : ¬ 1123993716 < 113569), state63, branch63]
  have state65 : q65 1123993716 = 60189663507985077 := by
    simp only [q65, if_neg (by decide : ¬ 1123993716 < 120409), state64, branch64]
  have state66 : q66 1123993716 = 60017567405981452 := by
    simp only [q66, if_neg (by decide : ¬ 1123993716 < 121801), state65, branch65]
  have state67 : q67 1123993716 = 59848060177139571 := by
    simp only [q67, if_neg (by decide : ¬ 1123993716 < 124609), state66, branch66]
  have state68 : q68 1123993716 = 59682003258901730 := by
    simp only [q68, if_neg (by decide : ¬ 1123993716 < 128881), state67, branch67]
  have state69 : q69 1123993716 = 59520201195145824 := by
    simp only [q69, if_neg (by decide : ¬ 1123993716 < 134689), state68, branch68]
  have state70 : q70 1123993716 = 59361546534801552 := by
    simp only [q70, if_neg (by decide : ¬ 1123993716 < 139129), state69, branch69]
  have state71 : q71 1123993716 = 59205973250318172 := by
    simp only [q71, if_neg (by decide : ¬ 1123993716 < 143641), state70, branch70]
  have state72 : q72 1123993716 = 59052570880397470 := by
    simp only [q72, if_neg (by decide : ¬ 1123993716 < 146689), state71, branch71]
  have state73 : q73 1123993716 = 58902052213724919 := by
    simp only [q73, if_neg (by decide : ¬ 1123993716 < 151321), state72, branch72]
  have state74 : q74 1123993716 = 58755096221905654 := by
    simp only [q74, if_neg (by decide : ¬ 1123993716 < 157609), state73, branch73]
  have state75 : q75 1123993716 = 58610136220559345 := by
    simp only [q75, if_neg (by decide : ¬ 1123993716 < 160801), state74, branch74]
  have state76 : q76 1123993716 = 58468515577382778 := by
    simp only [q76, if_neg (by decide : ¬ 1123993716 < 167281), state75, branch75]
  have state77 : q77 1123993716 = 58330782951560381 := by
    simp only [q77, if_neg (by decide : ¬ 1123993716 < 175561), state76, branch76]
  have state78 : q78 1123993716 = 58194140166158814 := by
    simp only [q78, if_neg (by decide : ¬ 1123993716 < 177241), state77, branch77]
  have state79 : q79 1123993716 = 58061157635040046 := by
    simp only [q79, if_neg (by decide : ¬ 1123993716 < 185761), state78, branch78]
  have state80 : q80 1123993716 = 57929213733695856 := by
    simp only [q80, if_neg (by decide : ¬ 1123993716 < 187489), state79, branch79]
  have state81 : q81 1123993716 = 57799547056348186 := by
    simp only [q81, if_neg (by decide : ¬ 1123993716 < 192721), state80, branch80]
  have state82 : q82 1123993716 = 57671447719660081 := by
    simp only [q82, if_neg (by decide : ¬ 1123993716 < 196249), state81, branch81]
  have state83 : q83 1123993716 = 57545496492646444 := by
    simp only [q83, if_neg (by decide : ¬ 1123993716 < 201601), state82, branch82]
  have state84 : q84 1123993716 = 57422173174869621 := by
    simp only [q84, if_neg (by decide : ¬ 1123993716 < 208849), state83, branch83]
  have state85 : q85 1123993716 = 57300316444431412 := by
    simp only [q85, if_neg (by decide : ¬ 1123993716 < 212521), state84, branch84]
  have state86 : q86 1123993716 = 57179347043594691 := by
    simp only [q86, if_neg (by decide : ¬ 1123993716 < 214369), state85, branch85]
  have state87 : q87 1123993716 = 57059791674070139 := by
    simp only [q87, if_neg (by decide : ¬ 1123993716 < 218089), state86, branch86]
  have state88 : q88 1123993716 = 56943652689901838 := by
    simp only [q88, if_neg (by decide : ¬ 1123993716 < 229441), state87, branch87]
  have state89 : q89 1123993716 = 56829776920306696 := by
    simp only [q89, if_neg (by decide : ¬ 1123993716 < 237169), state88, branch88]
  have state90 : q90 1123993716 = 56717175344947595 := by
    simp only [q90, if_neg (by decide : ¬ 1123993716 < 241081), state89, branch89]
  have state91 : q91 1123993716 = 56606767860803350 := by
    simp only [q91, if_neg (by decide : ¬ 1123993716 < 249001), state90, branch90]
  have state92 : q92 1123993716 = 56497554310828369 := by
    simp only [q92, if_neg (by decide : ¬ 1123993716 < 253009), state91, branch91]
  have state93 : q93 1123993716 = 56389971322382044 := by
    simp only [q93, if_neg (by decide : ¬ 1123993716 < 259081), state92, branch92]
  have state94 : q94 1123993716 = 56285229966841709 := by
    simp only [q94, if_neg (by decide : ¬ 1123993716 < 271441), state93, branch93]
  have state95 : q95 1123993716 = 56181194071597326 := by
    simp only [q95, if_neg (by decide : ¬ 1123993716 < 273529), state94, branch94]
  have state96 : q96 1123993716 = 56081016114522809 := by
    simp only [q96, if_neg (by decide : ¬ 1123993716 < 292681), state95, branch95]
  have state97 : q97 1123993716 = 55982233589727671 := by
    simp only [q97, if_neg (by decide : ¬ 1123993716 < 299209), state96, branch96]
  have state98 : q98 1123993716 = 55885526219750007 := by
    simp only [q98, if_neg (by decide : ¬ 1123993716 < 310249), state97, branch97]
  have state99 : q99 1123993716 = 55790170518016859 := by
    simp only [q99, if_neg (by decide : ¬ 1123993716 < 316969), state98, branch98]
  have state100 : q100 1123993716 = 55696095388424500 := by
    simp only [q100, if_neg (by decide : ¬ 1123993716 < 323761), state99, branch99]
  have state101 : q101 1123993716 = 55602586163293195 := by
    simp only [q101, if_neg (by decide : ¬ 1123993716 < 326041), state100, branch100]
  have state102 : q102 1123993716 = 55510293526305341 := by
    simp only [q102, if_neg (by decide : ¬ 1123993716 < 332929), state101, branch101]
  have state103 : q103 1123993716 = 55419863154392947 := by
    simp only [q103, if_neg (by decide : ¬ 1123993716 < 344569), state102, branch102]
  have state104 : q104 1123993716 = 55330615945246188 := by
    simp only [q104, if_neg (by decide : ¬ 1123993716 < 351649), state103, branch103]
  have state105 : q105 1123993716 = 55242507382205655 := by
    simp only [q105, if_neg (by decide : ¬ 1123993716 < 358801), state104, branch104]
  have state106 : q106 1123993716 = 55154924695511605 := by
    simp only [q106, if_neg (by decide : ¬ 1123993716 < 361201), state105, branch105]
  have state107 : q107 1123993716 = 55068477288501638 := by
    simp only [q107, if_neg (by decide : ¬ 1123993716 < 368449), state106, branch106]
  have state108 : q108 1123993716 = 54983104431169708 := by
    simp only [q108, if_neg (by decide : ¬ 1123993716 < 375769), state107, branch107]
  have state109 : q109 1123993716 = 54898545621601383 := by
    simp only [q109, if_neg (by decide : ¬ 1123993716 < 380689), state108, branch108]
  have state110 : q110 1123993716 = 54814462337230050 := by
    simp only [q110, if_neg (by decide : ¬ 1123993716 < 383161), state109, branch109]
  have state111 : q111 1123993716 = 54732238118750372 := by
    simp only [q111, if_neg (by decide : ¬ 1123993716 < 398161), state110, branch110]
  have state112 : q112 1123993716 = 54651538394013999 := by
    simp only [q112, if_neg (by decide : ¬ 1123993716 < 410881), state111, branch111]
  have state113 : q113 1123993716 = 54571316184799892 := by
    simp only [q113, if_neg (by decide : ¬ 1123993716 < 413449), state112, branch112]
  have state114 : q114 1123993716 = 54491794522838505 := by
    simp only [q114, if_neg (by decide : ¬ 1123993716 < 418609), state113, branch113]
  have state115 : q115 1123993716 = 54413188601396863 := by
    simp only [q115, if_neg (by decide : ¬ 1123993716 < 426409), state114, branch114]
  have state116 : q116 1123993716 = 54335498547344915 := by
    simp only [q116, if_neg (by decide : ¬ 1123993716 < 434281), state115, branch115]
  have state117 : q117 1123993716 = 54258230021428209 := by
    simp only [q117, if_neg (by decide : ¬ 1123993716 < 436921), state116, branch116]
  have state118 : q118 1123993716 = 54182551738806243 := by
    simp only [q118, if_neg (by decide : ¬ 1123993716 < 452929), state117, branch117]
  have state119 : q119 1123993716 = 54107527540377166 := by
    simp only [q119, if_neg (by decide : ¬ 1123993716 < 458329), state118, branch118]
  have state120 : q120 1123993716 = 54033357910485574 := by
    simp only [q120, if_neg (by decide : ¬ 1123993716 < 466489), state119, branch119]
  have state121 : q121 1123993716 = 53960243114853399 := by
    simp only [q121, if_neg (by decide : ¬ 1123993716 < 477481), state120, branch120]
  have state122 : q122 1123993716 = 53888357990984256 := by
    simp only [q122, if_neg (by decide : ¬ 1123993716 < 491401), state121, branch121]
  have state123 : q123 1123993716 = 53817459313340156 := by
    simp only [q123, if_neg (by decide : ¬ 1123993716 < 502681), state122, branch122]
  have state124 : q124 1123993716 = 53747722796835657 := by
    simp only [q124, if_neg (by decide : ¬ 1123993716 < 516961), state123, branch123]
  have state125 : q125 1123993716 = 53678925246721780 := by
    simp only [q125, if_neg (by decide : ¬ 1123993716 < 528529), state124, branch124]
  have state126 : q126 1123993716 = 53610850635804674 := by
    simp only [q126, if_neg (by decide : ¬ 1123993716 < 537289), state125, branch125]
  have state127 : q127 1123993716 = 53543451607482455 := by
    simp only [q127, if_neg (by decide : ¬ 1123993716 < 546121), state126, branch126]
  have state128 : q128 1123993716 = 53476559910470012 := by
    simp only [q128, if_neg (by decide : ¬ 1123993716 < 552049), state127, branch127]
  have state129 : q129 1123993716 = 53410553916113276 := by
    simp only [q129, if_neg (by decide : ¬ 1123993716 < 564001), state128, branch128]
  have state130 : q130 1123993716 = 53345219147814611 := by
    simp only [q130, if_neg (by decide : ¬ 1123993716 < 573049), state129, branch129]
  have state131 : q131 1123993716 = 53280379055258938 := by
    simp only [q131, if_neg (by decide : ¬ 1123993716 < 579121), state130, branch130]
  have state132 : q132 1123993716 = 53216348043832271 := by
    simp only [q132, if_neg (by decide : ¬ 1123993716 < 591361), state131, branch131]
  have state133 : q133 1123993716 = 53152780648286629 := by
    simp only [q133, if_neg (by decide : ¬ 1123993716 < 597529), state132, branch132]
  have state134 : q134 1123993716 = 53090504232953786 := by
    simp only [q134, if_neg (by decide : ¬ 1123993716 < 619369), state133, branch133]
  have state135 : q135 1123993716 = 53029140510224729 := by
    simp only [q135, if_neg (by decide : ¬ 1123993716 < 635209), state134, branch134]
  have state136 : q136 1123993716 = 52968828331491259 := by
    simp only [q136, if_neg (by decide : ¬ 1123993716 < 654481), state135, branch135]
  have state137 : q137 1123993716 = 52908765758629965 := by
    simp only [q137, if_neg (by decide : ¬ 1123993716 < 657721), state136, branch136]
  have state138 : q138 1123993716 = 52849560325691282 := by
    simp only [q138, if_neg (by decide : ¬ 1123993716 < 674041), state137, branch137]
  have state139 : q139 1123993716 = 52790610203825084 := by
    simp only [q139, if_neg (by decide : ¬ 1123993716 < 677329), state138, branch138]
  have state140 : q140 1123993716 = 52732051917425055 := by
    simp only [q140, if_neg (by decide : ¬ 1123993716 < 683929), state139, branch139]
  have state141 : q141 1123993716 = 52673736085901595 := by
    simp only [q141, if_neg (by decide : ¬ 1123993716 < 687241), state140, branch140]
  have state142 : q142 1123993716 = 52616225896553440 := by
    simp only [q142, if_neg (by decide : ¬ 1123993716 < 703921), state141, branch141]
  have state143 : q143 1123993716 = 52559757851120301 := by
    simp only [q143, if_neg (by decide : ¬ 1123993716 < 727609), state142, branch142]
  have state144 : q144 1123993716 = 52503632083659044 := by
    simp only [q144, if_neg (by decide : ¬ 1123993716 < 734449), state143, branch143]
  have state145 : q145 1123993716 = 52447735275948721 := by
    simp only [q145, if_neg (by decide : ¬ 1123993716 < 737881), state144, branch144]
  have state146 : q146 1123993716 = 52392165953870111 := by
    simp only [q146, if_neg (by decide : ¬ 1123993716 < 744769), state145, branch145]
  have state147 : q147 1123993716 = 52337576330280897 := by
    simp only [q147, if_neg (by decide : ¬ 1123993716 < 769129), state146, branch146]
  have state148 : q148 1123993716 = 52283301440554267 := by
    simp only [q148, if_neg (by decide : ¬ 1123993716 < 776161), state147, branch147]
  have state149 : q149 1123993716 = 52229205254167698 := by
    simp only [q149, if_neg (by decide : ¬ 1123993716 < 779689), state148, branch148]
  have state150 : q150 1123993716 = 52175425089166097 := by
    simp only [q150, if_neg (by decide : ¬ 1123993716 < 786769), state149, branch149]
  have state151 : q151 1123993716 = 52122925680762982 := by
    simp only [q151, if_neg (by decide : ¬ 1123993716 < 822649), state150, branch150]
  have state152 : q152 1123993716 = 52070694684536903 := by
    simp only [q152, if_neg (by decide : ¬ 1123993716 < 829921), state151, branch151]
  have state153 : q153 1123993716 = 52018967608296774 := by
    simp only [q153, if_neg (by decide : ¬ 1123993716 < 844561), state152, branch152]
  have state154 : q154 1123993716 = 51967865287137622 := by
    simp only [q154, if_neg (by decide : ¬ 1123993716 < 863041), state153, branch153]
  have state155 : q155 1123993716 = 51917217214649387 := by
    simp only [q155, if_neg (by decide : ¬ 1123993716 < 877969), state154, branch154]
  have state156 : q156 1123993716 = 51866818329606383 := by
    simp only [q156, if_neg (by decide : ¬ 1123993716 < 885481), state155, branch155]
  have state157 : q157 1123993716 = 51816793595873703 := by
    simp only [q157, if_neg (by decide : ¬ 1123993716 < 896809), state156, branch156]
  have state158 : q158 1123993716 = 51767127949005725 := by
    simp only [q158, if_neg (by decide : ¬ 1123993716 < 908209), state157, branch157]
  have state159 : q159 1123993716 = 51718232256385253 := by
    simp only [q159, if_neg (by decide : ¬ 1123993716 < 935089), state158, branch158]
  have state160 : q160 1123993716 = 51669577428460365 := by
    simp only [q160, if_neg (by decide : ¬ 1123993716 < 942841), state159, branch159]
  have state161 : q161 1123993716 = 51621255459685861 := by
    simp only [q161, if_neg (by decide : ¬ 1123993716 < 954529), state160, branch160]
  have state162 : q162 1123993716 = 51573234745662479 := by
    simp only [q162, if_neg (by decide : ¬ 1123993716 < 966289), state161, branch161]
  have state163 : q163 1123993716 = 51525600698378451 := by
    simp only [q163, if_neg (by decide : ¬ 1123993716 < 982081), state162, branch162]
  have state164 : q164 1123993716 = 51478284108763993 := by
    simp only [q164, if_neg (by decide : ¬ 1123993716 < 994009), state163, branch163]
  have state165 : q165 1123993716 = 51431511623675484 := by
    simp only [q165, if_neg (by decide : ¬ 1123993716 < 1018081), state164, branch164]
  have state166 : q166 1123993716 = 51384945948441665 := by
    simp only [q166, if_neg (by decide : ¬ 1123993716 < 1026169), state165, branch165]
  have state167 : q167 1123993716 = 51338667554373721 := by
    simp only [q167, if_neg (by decide : ¬ 1123993716 < 1038361), state166, branch166]
  have state168 : q168 1123993716 = 51292492588581081 := by
    simp only [q168, if_neg (by decide : ¬ 1123993716 < 1042441), state167, branch167]
  have state169 : q169 1123993716 = 51246773149226810 := by
    simp only [q169, if_neg (by decide : ¬ 1123993716 < 1062961), state168, branch168]
  have state170 : q170 1123993716 = 51201125819193797 := by
    simp only [q170, if_neg (by decide : ¬ 1123993716 < 1067089), state169, branch169]
  have state171 : q171 1123993716 = 51155716095096375 := by
    simp only [q171, if_neg (by decide : ¬ 1123993716 < 1079521), state170, branch170]
  have state172 : q172 1123993716 = 51110716472008812 := by
    simp only [q172, if_neg (by decide : ¬ 1123993716 < 1100401), state171, branch171]
  have state173 : q173 1123993716 = 51065808812909084 := by
    simp only [q173, if_neg (by decide : ¬ 1123993716 < 1104601), state172, branch172]
  have state174 : q174 1123993716 = 51021278012778001 := by
    simp only [q174, if_neg (by decide : ¬ 1123993716 < 1125721), state173, branch173]
  have state175 : q175 1123993716 = 50976830909711970 := by
    simp only [q175, if_neg (by decide : ¬ 1123993716 < 1129969), state174, branch174]
  have state176 : q176 1123993716 = 50932604074360020 := by
    simp only [q176, if_neg (by decide : ¬ 1123993716 < 1142761), state175, branch175]
  have state177 : q177 1123993716 = 50889036828407278 := by
    simp only [q177, if_neg (by decide : ¬ 1123993716 < 1181569), state176, branch176]
  have state178 : q178 1123993716 = 50845606563116805 := by
    simp only [q178, if_neg (by decide : ¬ 1123993716 < 1190281), state177, branch177]
  have state179 : q179 1123993716 = 50802248570091086 := by
    simp only [q179, if_neg (by decide : ¬ 1123993716 < 1194649), state178, branch178]
  have state180 : q180 1123993716 = 50759048320608915 := by
    simp only [q180, if_neg (by decide : ¬ 1123993716 < 1203409), state179, branch179]
  have state181 : q181 1123993716 = 50716071600434999 := by
    simp only [q181, if_neg (by decide : ¬ 1123993716 < 1216609), state180, branch180]
  have partition := sifted_eq 1123993716 1096
  have levels : RoughRecursion.descending 1096 = l181 :=
    FourthRough.levels_eq.symm
  rw [levels] at partition
  exact partition.symm.trans ((sound181 1123993716).symm.trans state181)

private def mask : ℕ := 0x7dffff7fdf7f7fdfddfffffff7ffddf7ff7ffdffff7dd77ff5ffdf7fdffd7fffffffff7fffff7ff7f77f7fd7fffdff5fffffff7df7fff7f7fd7fffddffdfdf7fdfff7df77ff5ffdfffd7dfffdf5fffff7fffdffffff77d7ffffff5dfdf77f7ffffdfffffff5df7ffdf7fffffffdf7ffdffdff5f7fff7f7ddf5fffffdd7fffff77df7ff7ff7fffff5ffdf7fd7fdffffddf5f77dffdfff75ffdf75ffffffffddf7ffddffffdff7ff5f7fdfff7fff5fffff5ffff7fdf7dfdf75f7ffffd7fffdf7ff7fdfdff7dffffffffffff7fff7f7fdfff7fd7ffffffdffff7dfffff5ffff7fdffd75fffff7ff7ffff77dfdf7fff7ffff7dffff7fdf7ffff75ff7ffdd7ffffdfddfdfffffffffffffffffdd77f7ffffdffffddf7d7ff7ffffffdf77f7dd7fdf7f77fffffddf5dffff7d77f7fff5fffffff7fd7fdf7ff7ff7dfff7dfffffff7df7ffffdfddf7ffff7fffdffdff5ff7d7fd7fdffdfdf7ffffdfdff7dfffffff7ffdf77dfdffdf7fdffdf7df7ffffffffdfffdffff5dfff7fdffdfdffdd7ffffd7fffdffff77fffff7ff5fffff7ffff7dffff77df7ffdfffff5ff7dffdffff7ff7f7dff7dffdfdfffff5dfff7ddf7df5ffff7ff7ff7fffdfffd7ffffdf7fffff7ff7ffff7ddffffffffd7df77ff7ffddfff7fff7ffdffffffd7dffdffff7dffffffff7ff5f7ffffdfddffff7ff7ff7dfdd7ffffffdf77fffffdffff7fdffffdff7dfdf7ff7fd7fd77ffff7fff7f7df7fff7f7dff7fffdffff7f7ff7fdffd7dff7ff7df7ffdf7fdf5f7ffffdfffffdfff77fffffdf75dfdfffffff7fffdffdfffdf7dffdfdfffff7f77f7fff7dffffddf7ffddffff7ff7d7ffffdf7ff7f7dff7fffdf5dfdf7ff77d7ff77df7ff7d7ff7fd7ddffffddfff7dfffdfff7fff7f7ddffff5f7fdf7ffffffff5fffffff7fd7fdfdf75fffffffffffdff7f7fdffff5ffff7ff7ffffff7ff5ff5ff7dffdffdf7ffff77f7fffddfff7fff7dfdf75fffff5fffdfdff7fffffff77ffff77dfdf77d7ff7df77ff5f75dfffffffddf5fffdffffdf7fff7ffdf7ffffff5fffffff7fd7fd7fffdfffff7d7ffffdfdffdf77fffd7fdfffffff7dfffffdfdfffffff7fff5df7ff7dffd7ffffff7ffdf7ff7ffffffff7fff7fffd77ff7ffddf7d7fff7ff7ffdf7fffdf7dfffff7d77ffff7dffff7fd7fd7fff5ffdff7dffdfdffdffff7dffff7ffffdf5f7dd7fd7df75ffdfffff7dfdf7ffffffdf7fffdffddffff7fffffdffddfdff7ffff7fdffdf7f7dff7f7df7fff7ffdff7f7fffddfdffddffffff75ff5ffdff7fffdf7ffdf7df7fdfdffdfffff7d77f7fff7ffffffdffdffdfddfff75fffdffdffff7f77d7ff7dff7ffdfffdf7fffd7dfffff7fffd7dfffff7f77ff7dfdfffdfff7fdfff7df7fdfff77dffdffdf5ffdf75fffdffffddfff7ffffffffffff5f7ddf7f7fff7ff5ffff7fffdf7fdfdf77fffdffd75fffffffffdfdf77dfdff7ffffffdf7ff5f7fdf7ffff7ddf7ffdff7ffdfffdffffdd7fffdfffffdff5f77ffdff7ffff75ff7fffdffdffff7f77dffffdffdff7dffdfff77ffdfffdfffffdffdf7f7df7ff7ffffff7f7ff7fffdfffff7ffff77ffdf7fdfdff7fffdfddffffff77fffd7df7fff7ff7d7ff7ffffdfdffdffffffffdfffffff77f7fdf7ffff7dfffd7fdffff7ffddffdfdd77df7f7df7fdffdf7ffdf77ff7dfdffddf7ffdffffffdffdf5ff7df7f7ddffdfffffd77f7dffdffdfffdf7dfdf75fffff7ffffffd7fdf5f7ffffffdd77ffdf77dffdfff75dfdff5f7ffffdffdfffffdfff7ff7fff7ffdffff7ffffff5ffdffff7df7dff7ffdd7ff7fdffff7fffff7fffdf5dfdfffdf7f7fff7ff7ffdffff7ff7dff7f75dffd7fd7ddf7f7fdffffdff5ffff7dfffdfff7dfffffdf7fd7dffffffffdf77ffff77dfdffff7fd7ff7ddfdff5f7ff7fdffff7f75fffd7dfffffffffd77fffdf5ff7ffff7fdffff5ffdfffdf7dfdfffffdffdf7fdffd7fffdf7ffffffff77ff7f75d7ff7ff7fffdffffffffddffff7ff5df7ffddf7ff5fffd7ff7df77ff7ff5f77ffdff7df7ffdfffdffff7dfdffff7fffdffdff7f77f7fd7fffddfff77ff7ffdf7fdf7ff5ff7ffdffdffff7fdffdffd7ffffffdd7fd7fd7fdfdf75ffffffdf5dfff77d77dfff7fffffffdfff7ff7ddf7f75fffffff7dffff75dfffffff7dfdfffff7ffff7dff7fffd77f7fdf7dfdf77fffdfff7dffdfffff7d7ffffff7f75d7fdffff5ffff77ff7f7fdfdffff75ff7f7dfffdfdfffffffffd7fffdfffd7ff7dd77ff7ff5ff7ffdffdffff7ffffd7ff7fff7ff7dfffffff7ff5f7fdffdffd7fffff75ffffffff5ff7ffff77f7ddffffdff5df7dfdf77fffffdff7fffdfdffdfffd7ff7fffdffff7ddffdffd77ffdf7ddf7dffdffff7f7ff77fffdf5ff7ffdd7ff7dff5ffdffdff7f7dfffff5fffff7dfdff5fffff7dffdfdfffdfff77d7ff7ff7fdfdff5ff7dffffdffffffffffffdf7dfff7df7ff7dff5ff7fffff7dffdf7df5f7dff7dfdd75dfff7ff77d7dfffffffffdfff7fdfdffdfffdf7f7fdffdf7ff7d77fffff5ffff7dfffd7fffdffffffff7d7ddffff7ffdf7fffddfdfffff7dfff7ff7ffffff5d7ff7ffffffdff7ffff7ffffffff7ddf7ffdfffdfdf7ff7ff7dffdff7ff7f7fdfffffdffffdfffffdf77ffffffdffd7fff5dfff7fdffdffffddf7f77df7ffdffddffff7f77ffdffdffdfffd77dffd7fffdffdd7fffddf7df7ff7f7fdffdffffdf7fd77d7ffffdfdffdfffd7fd75ffffffdfffffd7ddf7ff5ffff7fdf5ff5f7ff7fdffff7ff7ff5ff7ffff7fff5f7ffffdffd7fdfdfffdf7fffff5ffdff5fffffff77ffdff5fffd7ddffff7ff7ffff7fdffdf5f7df77fffdf7ff7ff5fffdfdd77dffff7f7fdfdf7ddffff7d7fffffffdffff7f7ffffd77ff5f7fff7f7ffffdfff7dff7f7dfffdfffffdf7dfdd7dff7fffdf7d7fff7ffff7df77dffff5ffdf77f7ffffff7ff5f7ff7fffff7fffff77ff7dffdffffff77d7fffdffddf5fffd7ff7ff77ffffffdf7dfdf7fffdff7fffffdf7ddfffffd77ffdf7ddf7ffffffdffdf5ffdff7dfff7fffdffffffdf7ffddffff5f7dfffffdd77fffffffffd7ff7fff7f7df77ffdd75dfffffdffffff7dff7fffd7ff7ffffdfff77df7dffd7ddffff7ffffffff7dfdf7df77ffdf7dffdff5d77ffffffffff77f77dffd75ffdff7ff7dffff5ffdff7f7fdfff7fff7ffddffffdf7dff7f77ff7ffdffdff7f7ddffd7fdffff5ff7df7f7fd7fdf5f77fffdfdf7fdffff7df7ffdffdffdff5f7fdfff7dff7f7ddffdfdfffff7ffddfffffff7ffdffdf77f7fdf7fffffdf77f7fd7fff7f7ff77dfdfffdfff77f77f7df7ddf7f7ddfff7fff7ffdffddfff7dd7dffffffd7ffffff5df5f7ddfff7fff7ffdff7fffdffd7fdf7f77f77dffd7fffdfffff7dfff75ffff7fdffdfffffff5f7ffffdfff7fdffffddfff7ddf7ffffffff7ffff75ff7ffdf7fffddffff5ff5fffffff77ffffffd7fdfdf75ffff75dfff7fffdff5fffff7f7fdfdffff75f7ffffdf5ff5ffdd77d7fdffffdfffdf7f7dfffdf7ffdff7ffdfffdfff7fdfff7ff7fdfdf7df7fdffffddf7ff5fffdfff7ffffff5f77ffddffdf7fffff7f7fdfdffdff5fffffff77df7f77f77ffff7dffdf77dfffffff7ffdf7ddfffffd75ffff77df7f7dffdffff75f77f7ddffffffffdffdffdf5ffdff7f7fdffff7dfff77fffdfdff7dfdffff7ff7df7ddffff7d7fdffdf7dfdfffdf7d7ff7fdf7f7df77f7dfffdf7ffddffdfddfdff7ff5dffffff77ffdf7ffffdffdfddfdf7fd7fd7ff7fff7f7dffffffff5dfdf7fffff7dd7ddfffffd7ffffdf5dffffff77ffff7dff5ff7dffd7df77ffdf7dff7ffff77fffff7d77dfdf7dffdf75ffffffff7ff7ff5fffd7fdfddffffdfffffdffddffffddf7f7ffffff5fffff7f7fff7df5f7ff77ffff77dfff7ff7ff7dff7ffdfffd7ffffdfddf7ff7ff7f7dffddf7f77fffffdfffdffffdd7fd7fdffff7ff5dffffdf77ff5ff5ff7ffff7fffff7fdf7f7dfffdfdff5ffffffdf7ff5f7fff7d7df7fdf7fffffff7fdfdff7fffdfff7ddf7ff5ffff77ffff77df7ff7f77ffdf7ddfdfffff7f7ffffff5fffdffd7ff7fdfff75dffffdd7ffffff7f7ffffdffdfff7dd7fdfdff5ffdfffd77f7df77ffff7ff7fffdffddfdf77f7fd7dfffff7f77d7ff7fd7dfffff5ffffffd7fffffffdf7fffdfdff5f7fff7dfff77ff7ff5f7ff7ddffdf7f7ff77dffd7fffdf77dffd7ffffdfdff5fffdffdf7ff5f77dffdfff7ffffffff77f7dffdff7ffdf7ff7df75fffff5d7fd7dff7df7ffdf7ffffdf5dfff77f7fffdff5dffffdfffd7ff7dffdf77ff7dfdffddf7ffddf7fffdf7ff7fffff7f7fdf5ffdfffd77d7ffffff5f7ff7fdfddf7ffffffdf7ffff75ffdff5f7fd7ff77ffff77fffdfdf7ddf7ff7df7f7ddfddfdf7fff7dffd77ffdff5fffdfdff7ffff75ff7dfdffdffffffff7dfff77ff5f77ffffffd7fdfdf7fdfffffdffdf7ffdd77ffddf7ffff7dd7fd7fdffff7ff7f77dfff7fffff7df7fdfdd7dffdff7dfff7ffffdf5fffdfffffff7ff5ffddf7f7ff7dffff75df7ffdffdffdf7dfffffddfffffff5dffdfff77dfff77f77dfddffffdf77fffdfff77ff5f7ddffd7fd7ddfdf7dff7f7fd7ddffff5f7fffdfffdf7fffdfffffdffff5fffd7fdffd7fdfff7ffffffdf77dfdff7d77ffdf7fdffff7f7ffffd7dffdf7fffff7fdffdfff77ff7f7dffddf7f7df77d7fd7ffffffdf77f7fff7ff5f7dfffdfdd77ffff7fd7fd7fff5fffffddfff7fdf5ff5ff7dffd7dfffdffff7ff7f7fffddf5f7fd77fffdfdfffffff7fdfddffff5fffff7dfffffdfdff7df7d7dff7dfdf7df7fd7ff7fdf5f7dff7fffdfddf7f75fffffdff7ff7f7fd7fdfdffdff5ff7df7ffdf77dfdffff77ffff7dffffffdfff7ff77ffff7dfffd7fd7ddf5f77ff7dfdf7dff7f77ffffffdf5dffffdf7fdfddf7ffdff5d77d7fff7fffffff7fdfddf7dffffff77d7ff75ffff75f7ffffdf5df7ff5df7f7df7dfffffff77ffdff7ffdf7dfffd7dffdfffffdd77fffdffdfdff7f77ffdf7ffffff7df7d7ff7ddffff7f7ff7fff5ff5f77df7ffdd7fdf7f7dd7ff7fdf7ffdffdf7fdfffffff7ffddffd7dd77fffff7f7fffddf5ffff7ff7ff7dff7df5f75fffdffff7df7f7fff7dffd7fffff75df7ffdff5ffff7df77dffff5ffdffdf7fffdff7dfdff5ff7ffffffdfdf7fd7fd7dff5ff5ff5f7fdfffffdffff5dfff7dd7fff7ff7d7ff7dfffdf5fffff7d7df75ffdfffff7ffff77ff5f75f77fffdfddfff7fd77ffdff5ffff7ddfff7fd7dfffff7df7f7fdfddf7ffdd7ff7fff7df7f7ddf7ffdff5ff7ff5ff7d7dd7fdf7ff7f7ffffd75dfdfffdffffdf7fff5fffd7fd7ff77ff5f77df7d7ffffff7ff5d7ffffdfddfdf7ff77dffd77fffffdfffd7fdffffdf77ff7dffdfddfff77f7fd7ffffff5f7ddfff7ff7fdfdf7dff7f7fffddf7f7ddfff7fff5df5ffdff7ffddfdff5ff7d77f7dd77df7f75ff7ffdffddfdfffd7ff7ffffdf5f77f7fdffff7fffffddf7f7ff7ddfff7df7ff7ddf5df7ffdf77d7dfffff5ffddf7dfdd7fff7f75fffdfdf77fffff7fffdfdff5df5fffd7ff7fd75ffdf7fdfff7fd7fdf7f75df7f7dfffff5fffd7fffdf7dffdff5d77dfff7fff7f7ff7fdffd77dffff7df7dfdff5ffdff5dfffffd77dffffdff7d7dd7ddfff77f77f7ddf7ff7f7ff7ff7dd75ff7ff7d77f7dd77ffdff7fffdfdf7dffffffff7d7ff75df5f75ffff7fdffdf5f7ddffdfdf7dff7f7fd7ffffdf7dfdf

private theorem mask_ok :
    mask = lowBits (FourthSmallBand001.mask >>> 0) 32423 := by fourth_kernel_rfl

private theorem bit_ok {p : ℕ} (lower : 1103 < p) (upper : p ≤ 33526) :
    mask.testBit (p - 1104) = false ↔ p.Prime := by
  rw [mask_ok]
  have checked := mask_segment_prime_iff (a := 1103) (offset := 0) (k := 32423)
    (rows_ok 262144) (by decide) (by decide) (by decide) FourthSmallBand001.mask_ok (by decide)
    (show p - 1104 < 32423 by omega)
  simpa only [show 1103 + 0 + 1 + (p - 1104) = p by omega] using checked

private def computed (left right : ℕ) :=
  evalSlice 1123993716 1103 mask FifthRough.read left right

private theorem add_slices {a b c l r total : ℕ} (ab : a ≤ b) (bc : b ≤ c)
    (left : computed a b = l) (right : computed b c = r) (sum : l + r = total) :
    computed a c = total :=
  (slice_join ab bc).trans ((congrArg₂ (· + ·) left right).trans sum)

private theorem computed_sound : computed 1104 33527 = semiprimeSum 1123993716 1103 := by
  have root : (1123993716 : ℕ).sqrt = 33526 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  apply evalSemiprimes_sound (show 33527 = (1123993716 : ℕ).sqrt + 1 by rw [root])
  · intro p hp hs
    exact bit_ok hp (by omega)
  · intro p _ _
    exact FifthRough.read_correct (p - 1)
  · intro p _ _
    exact FifthRough.read_correct (1123993716 / p)

private theorem slice1104 : computed 1104 1360 = 1247922404602530 := by fourth_kernel_rfl
private theorem slice1360 : computed 1360 1616 = 1236929046631415 := by fourth_kernel_rfl
private theorem slice1616 : computed 1616 1872 = 875133183866979 := by fourth_kernel_rfl
private theorem slice1872 : computed 1872 2128 = 820876384490284 := by fourth_kernel_rfl
private theorem slice2128 : computed 2128 2384 = 776364746981159 := by fourth_kernel_rfl
private theorem slice2384 : computed 2384 2640 = 564616295607505 := by fourth_kernel_rfl
private theorem slice2640 : computed 2640 2896 = 665124005968390 := by fourth_kernel_rfl
private theorem slice2896 : computed 2896 3152 = 476651901960733 := by fourth_kernel_rfl
private theorem slice3152 : computed 3152 3408 = 519796019741232 := by fourth_kernel_rfl
private theorem slice3408 : computed 3408 3664 = 469262784459893 := by fourth_kernel_rfl
private theorem slice3664 : computed 3664 3920 = 440234307533415 := by fourth_kernel_rfl
private theorem slice3920 : computed 3920 4176 = 389385099741666 := by fourth_kernel_rfl
private theorem slice4176 : computed 4176 4432 = 355938920987148 := by fourth_kernel_rfl
private theorem slice4432 : computed 4432 4688 = 360360407283176 := by fourth_kernel_rfl
private theorem slice4688 : computed 4688 4944 = 309394673738807 := by fourth_kernel_rfl
private theorem slice4944 : computed 4944 5200 = 327378920981249 := by fourth_kernel_rfl
private theorem slice5200 : computed 5200 5456 = 291711860601374 := by fourth_kernel_rfl
private theorem slice5456 : computed 5456 5712 = 298937940640003 := by fourth_kernel_rfl
private theorem slice5712 : computed 5712 5968 = 268872062958479 := by fourth_kernel_rfl
private theorem slice5968 : computed 5968 6224 = 257750671334968 := by fourth_kernel_rfl
private theorem slice6224 : computed 6224 6480 = 257159315823347 := by fourth_kernel_rfl
private theorem slice6480 : computed 6480 6736 = 230858698173821 := by fourth_kernel_rfl
private theorem slice6736 : computed 6736 6992 = 247150511475886 := by fourth_kernel_rfl
private theorem slice6992 : computed 6992 7248 = 216022571468594 := by fourth_kernel_rfl
private theorem slice7248 : computed 7248 7504 = 171706664844401 := by fourth_kernel_rfl
private theorem slice7504 : computed 7504 7760 = 253274438072400 := by fourth_kernel_rfl
private theorem slice7760 : computed 7760 8016 = 168431830487240 := by fourth_kernel_rfl
private theorem slice8016 : computed 8016 8272 = 190821841944469 := by fourth_kernel_rfl
private theorem slice8272 : computed 8272 8528 = 172215425372980 := by fourth_kernel_rfl
private theorem slice8528 : computed 8528 8784 = 205836450300515 := by fourth_kernel_rfl
private theorem slice8784 : computed 8784 9040 = 169086115412118 := by fourth_kernel_rfl
private theorem slice9040 : computed 9040 9296 = 176835075294378 := by fourth_kernel_rfl
private theorem slice9296 : computed 9296 9552 = 189764655497650 := by fourth_kernel_rfl
private theorem slice9552 : computed 9552 9808 = 150214539471866 := by fourth_kernel_rfl
private theorem slice9808 : computed 9808 10064 = 141470727986041 := by fourth_kernel_rfl
private theorem slice10064 : computed 10064 10320 = 171069571645663 := by fourth_kernel_rfl
private theorem slice10320 : computed 10320 10576 = 134790455260459 := by fourth_kernel_rfl
private theorem slice10576 : computed 10576 10832 = 137052178455449 := by fourth_kernel_rfl
private theorem slice10832 : computed 10832 11088 = 144287976932618 := by fourth_kernel_rfl
private theorem slice11088 : computed 11088 11344 = 130918402975234 := by fourth_kernel_rfl
private theorem slice11344 : computed 11344 11600 = 128107045587404 := by fourth_kernel_rfl
private theorem slice11600 : computed 11600 11856 = 120550049680977 := by fourth_kernel_rfl
private theorem slice11856 : computed 11856 12112 = 136959788824631 := by fourth_kernel_rfl
private theorem slice12112 : computed 12112 12368 = 115506068228736 := by fourth_kernel_rfl
private theorem slice12368 : computed 12368 12624 = 149234497598932 := by fourth_kernel_rfl
private theorem slice12624 : computed 12624 12880 = 106376763402314 := by fourth_kernel_rfl
private theorem slice12880 : computed 12880 13136 = 130422236848511 := by fourth_kernel_rfl
private theorem slice13136 : computed 13136 13392 = 106609832160313 := by fourth_kernel_rfl
private theorem slice13392 : computed 13392 13648 = 104647123655186 := by fourth_kernel_rfl
private theorem slice13648 : computed 13648 13904 = 127159417861260 := by fourth_kernel_rfl
private theorem slice13904 : computed 13904 14160 = 96386634666534 := by fourth_kernel_rfl
private theorem slice14160 : computed 14160 14416 = 86631044087531 := by fourth_kernel_rfl
private theorem slice14416 : computed 14416 14672 = 112159320936070 := by fourth_kernel_rfl
private theorem slice14672 : computed 14672 14928 = 110115205885992 := by fourth_kernel_rfl
private theorem slice14928 : computed 14928 15184 = 93099498576951 := by fourth_kernel_rfl
private theorem slice15184 : computed 15184 15440 = 113331519335277 := by fourth_kernel_rfl
private theorem slice15440 : computed 15440 15696 = 100423806416597 := by fourth_kernel_rfl
private theorem slice15696 : computed 15696 15952 = 94938878328553 := by fourth_kernel_rfl
private theorem slice15952 : computed 15952 16208 = 86190467791955 := by fourth_kernel_rfl
private theorem slice16208 : computed 16208 16464 = 84768475906317 := by fourth_kernel_rfl
private theorem slice16464 : computed 16464 16720 = 83352982767701 := by fourth_kernel_rfl
private theorem slice16720 : computed 16720 16976 = 75183628722708 := by fourth_kernel_rfl
private theorem slice16976 : computed 16976 17232 = 90037644495822 := by fourth_kernel_rfl
private theorem slice17232 : computed 17232 17488 = 85046818847675 := by fourth_kernel_rfl
private theorem slice17488 : computed 17488 17744 = 77596711104237 := by fourth_kernel_rfl
private theorem slice17744 : computed 17744 18000 = 85108051625900 := by fourth_kernel_rfl
private theorem slice18000 : computed 18000 18256 = 83671346729714 := by fourth_kernel_rfl
private theorem slice18256 : computed 18256 18512 = 79285858152246 := by fourth_kernel_rfl
private theorem slice18512 : computed 18512 18768 = 63502168401389 := by fourth_kernel_rfl
private theorem slice18768 : computed 18768 19024 = 56768218667941 := by fourth_kernel_rfl
private theorem slice19024 : computed 19024 19280 = 69533253886772 := by fourth_kernel_rfl
private theorem slice19280 : computed 19280 19536 = 79091825306925 := by fourth_kernel_rfl
private theorem slice19536 : computed 19536 19792 = 64222935384026 := by fourth_kernel_rfl
private theorem slice19792 : computed 19792 20048 = 73251012446291 := by fourth_kernel_rfl
private theorem slice20048 : computed 20048 20304 = 66666265890197 := by fourth_kernel_rfl
private theorem slice20304 : computed 20304 20560 = 67894382450284 := by fourth_kernel_rfl
private theorem slice20560 : computed 20560 20816 = 59065952278819 := by fourth_kernel_rfl
private theorem slice20816 : computed 20816 21072 = 62726811194504 := by fourth_kernel_rfl
private theorem slice21072 : computed 21072 21328 = 59136990311499 := by fourth_kernel_rfl
private theorem slice21328 : computed 21328 21584 = 62546570483333 := by fourth_kernel_rfl
private theorem slice21584 : computed 21584 21840 = 61318788521652 := by fourth_kernel_rfl
private theorem slice21840 : computed 21840 22096 = 61996996921342 := by fourth_kernel_rfl
private theorem slice22096 : computed 22096 22352 = 54298756212649 := by fourth_kernel_rfl
private theorem slice22352 : computed 22352 22608 = 46774392682745 := by fourth_kernel_rfl
private theorem slice22608 : computed 22608 22864 = 60205979908239 := by fourth_kernel_rfl
private theorem slice22864 : computed 22864 23120 = 56595256599541 := by fourth_kernel_rfl
private theorem slice23120 : computed 23120 23376 = 49316439633501 := by fourth_kernel_rfl
private theorem slice23376 : computed 23376 23632 = 46201083024852 := by fourth_kernel_rfl
private theorem slice23632 : computed 23632 23888 = 50702725258961 := by fourth_kernel_rfl
private theorem slice23888 : computed 23888 24144 = 56803419955904 := by fourth_kernel_rfl
private theorem slice24144 : computed 24144 24400 = 35727494562788 := by fourth_kernel_rfl
private theorem slice24400 : computed 24400 24656 = 36683158556489 := by fourth_kernel_rfl
private theorem slice24656 : computed 24656 24912 = 39172678009930 := by fourth_kernel_rfl
private theorem slice24912 : computed 24912 25168 = 41484767543585 := by fourth_kernel_rfl
private theorem slice25168 : computed 25168 25424 = 41902664697590 := by fourth_kernel_rfl
private theorem slice25424 : computed 25424 25680 = 40583353966786 := by fourth_kernel_rfl
private theorem slice25680 : computed 25680 25936 = 36388073169216 := by fourth_kernel_rfl
private theorem slice25936 : computed 25936 26192 = 38380212467529 := by fourth_kernel_rfl
private theorem slice26192 : computed 26192 26448 = 37137353506385 := by fourth_kernel_rfl
private theorem slice26448 : computed 26448 26704 = 32978841705587 := by fourth_kernel_rfl
private theorem slice26704 : computed 26704 26960 = 38364571436422 := by fourth_kernel_rfl
private theorem slice26960 : computed 26960 27216 = 27995596060375 := by fourth_kernel_rfl
private theorem slice27216 : computed 27216 27472 = 25744140616528 := by fourth_kernel_rfl
private theorem slice27472 : computed 27472 27728 = 24793079459202 := by fourth_kernel_rfl
private theorem slice27728 : computed 27728 27984 = 36333024178100 := by fourth_kernel_rfl
private theorem slice27984 : computed 27984 28240 = 24995122616298 := by fourth_kernel_rfl
private theorem slice28240 : computed 28240 28496 = 22846707488947 := by fourth_kernel_rfl
private theorem slice28496 : computed 28496 28752 = 31683037591546 := by fourth_kernel_rfl
private theorem slice28752 : computed 28752 29008 = 20653302184322 := by fourth_kernel_rfl
private theorem slice29008 : computed 29008 29264 = 23947745889998 := by fourth_kernel_rfl
private theorem slice29264 : computed 29264 29520 = 20168018048981 := by fourth_kernel_rfl
private theorem slice29520 : computed 29520 29776 = 18282865399804 := by fourth_kernel_rfl
private theorem slice29776 : computed 29776 30032 = 15734926064770 := by fourth_kernel_rfl
private theorem slice30032 : computed 30032 30288 = 18134799959734 := by fourth_kernel_rfl
private theorem slice30288 : computed 30288 30544 = 14913239087497 := by fourth_kernel_rfl
private theorem slice30544 : computed 30544 30800 = 13104286226525 := by fourth_kernel_rfl
private theorem slice30800 : computed 30800 31056 = 14169305438911 := by fourth_kernel_rfl
private theorem slice31056 : computed 31056 31312 = 14237785710848 := by fourth_kernel_rfl
private theorem slice31312 : computed 31312 31568 = 10082877829103 := by fourth_kernel_rfl
private theorem slice31568 : computed 31568 31824 = 8999199905750 := by fourth_kernel_rfl
private theorem slice31824 : computed 31824 32080 = 7454744652317 := by fourth_kernel_rfl
private theorem slice32080 : computed 32080 32336 = 7552044346770 := by fourth_kernel_rfl
private theorem slice32336 : computed 32336 32592 = 7037535525412 := by fourth_kernel_rfl
private theorem slice32592 : computed 32592 32848 = 4350581852400 := by fourth_kernel_rfl
private theorem slice32848 : computed 32848 33104 = 2988704780156 := by fourth_kernel_rfl
private theorem slice33104 : computed 33104 33360 = 1731121117102 := by fourth_kernel_rfl
private theorem slice33360 : computed 33360 33527 = 283587136221 := by fourth_kernel_rfl

private theorem semiprimes : semiprimeSum 1123993716 1103 = 19640150579442868 := by
  apply computed_sound.symm.trans
  have sum0 := slice1104
  have sum1 : computed 1104 1616 = 2484851451233945 :=
    add_slices (b := 1360) (by decide) (by decide) sum0 slice1360 (by decide)
  have sum2 : computed 1104 1872 = 3359984635100924 :=
    add_slices (b := 1616) (by decide) (by decide) sum1 slice1616 (by decide)
  have sum3 : computed 1104 2128 = 4180861019591208 :=
    add_slices (b := 1872) (by decide) (by decide) sum2 slice1872 (by decide)
  have sum4 : computed 1104 2384 = 4957225766572367 :=
    add_slices (b := 2128) (by decide) (by decide) sum3 slice2128 (by decide)
  have sum5 : computed 1104 2640 = 5521842062179872 :=
    add_slices (b := 2384) (by decide) (by decide) sum4 slice2384 (by decide)
  have sum6 : computed 1104 2896 = 6186966068148262 :=
    add_slices (b := 2640) (by decide) (by decide) sum5 slice2640 (by decide)
  have sum7 : computed 1104 3152 = 6663617970108995 :=
    add_slices (b := 2896) (by decide) (by decide) sum6 slice2896 (by decide)
  have sum8 : computed 1104 3408 = 7183413989850227 :=
    add_slices (b := 3152) (by decide) (by decide) sum7 slice3152 (by decide)
  have sum9 : computed 1104 3664 = 7652676774310120 :=
    add_slices (b := 3408) (by decide) (by decide) sum8 slice3408 (by decide)
  have sum10 : computed 1104 3920 = 8092911081843535 :=
    add_slices (b := 3664) (by decide) (by decide) sum9 slice3664 (by decide)
  have sum11 : computed 1104 4176 = 8482296181585201 :=
    add_slices (b := 3920) (by decide) (by decide) sum10 slice3920 (by decide)
  have sum12 : computed 1104 4432 = 8838235102572349 :=
    add_slices (b := 4176) (by decide) (by decide) sum11 slice4176 (by decide)
  have sum13 : computed 1104 4688 = 9198595509855525 :=
    add_slices (b := 4432) (by decide) (by decide) sum12 slice4432 (by decide)
  have sum14 : computed 1104 4944 = 9507990183594332 :=
    add_slices (b := 4688) (by decide) (by decide) sum13 slice4688 (by decide)
  have sum15 : computed 1104 5200 = 9835369104575581 :=
    add_slices (b := 4944) (by decide) (by decide) sum14 slice4944 (by decide)
  have sum16 : computed 1104 5456 = 10127080965176955 :=
    add_slices (b := 5200) (by decide) (by decide) sum15 slice5200 (by decide)
  have sum17 : computed 1104 5712 = 10426018905816958 :=
    add_slices (b := 5456) (by decide) (by decide) sum16 slice5456 (by decide)
  have sum18 : computed 1104 5968 = 10694890968775437 :=
    add_slices (b := 5712) (by decide) (by decide) sum17 slice5712 (by decide)
  have sum19 : computed 1104 6224 = 10952641640110405 :=
    add_slices (b := 5968) (by decide) (by decide) sum18 slice5968 (by decide)
  have sum20 : computed 1104 6480 = 11209800955933752 :=
    add_slices (b := 6224) (by decide) (by decide) sum19 slice6224 (by decide)
  have sum21 : computed 1104 6736 = 11440659654107573 :=
    add_slices (b := 6480) (by decide) (by decide) sum20 slice6480 (by decide)
  have sum22 : computed 1104 6992 = 11687810165583459 :=
    add_slices (b := 6736) (by decide) (by decide) sum21 slice6736 (by decide)
  have sum23 : computed 1104 7248 = 11903832737052053 :=
    add_slices (b := 6992) (by decide) (by decide) sum22 slice6992 (by decide)
  have sum24 : computed 1104 7504 = 12075539401896454 :=
    add_slices (b := 7248) (by decide) (by decide) sum23 slice7248 (by decide)
  have sum25 : computed 1104 7760 = 12328813839968854 :=
    add_slices (b := 7504) (by decide) (by decide) sum24 slice7504 (by decide)
  have sum26 : computed 1104 8016 = 12497245670456094 :=
    add_slices (b := 7760) (by decide) (by decide) sum25 slice7760 (by decide)
  have sum27 : computed 1104 8272 = 12688067512400563 :=
    add_slices (b := 8016) (by decide) (by decide) sum26 slice8016 (by decide)
  have sum28 : computed 1104 8528 = 12860282937773543 :=
    add_slices (b := 8272) (by decide) (by decide) sum27 slice8272 (by decide)
  have sum29 : computed 1104 8784 = 13066119388074058 :=
    add_slices (b := 8528) (by decide) (by decide) sum28 slice8528 (by decide)
  have sum30 : computed 1104 9040 = 13235205503486176 :=
    add_slices (b := 8784) (by decide) (by decide) sum29 slice8784 (by decide)
  have sum31 : computed 1104 9296 = 13412040578780554 :=
    add_slices (b := 9040) (by decide) (by decide) sum30 slice9040 (by decide)
  have sum32 : computed 1104 9552 = 13601805234278204 :=
    add_slices (b := 9296) (by decide) (by decide) sum31 slice9296 (by decide)
  have sum33 : computed 1104 9808 = 13752019773750070 :=
    add_slices (b := 9552) (by decide) (by decide) sum32 slice9552 (by decide)
  have sum34 : computed 1104 10064 = 13893490501736111 :=
    add_slices (b := 9808) (by decide) (by decide) sum33 slice9808 (by decide)
  have sum35 : computed 1104 10320 = 14064560073381774 :=
    add_slices (b := 10064) (by decide) (by decide) sum34 slice10064 (by decide)
  have sum36 : computed 1104 10576 = 14199350528642233 :=
    add_slices (b := 10320) (by decide) (by decide) sum35 slice10320 (by decide)
  have sum37 : computed 1104 10832 = 14336402707097682 :=
    add_slices (b := 10576) (by decide) (by decide) sum36 slice10576 (by decide)
  have sum38 : computed 1104 11088 = 14480690684030300 :=
    add_slices (b := 10832) (by decide) (by decide) sum37 slice10832 (by decide)
  have sum39 : computed 1104 11344 = 14611609087005534 :=
    add_slices (b := 11088) (by decide) (by decide) sum38 slice11088 (by decide)
  have sum40 : computed 1104 11600 = 14739716132592938 :=
    add_slices (b := 11344) (by decide) (by decide) sum39 slice11344 (by decide)
  have sum41 : computed 1104 11856 = 14860266182273915 :=
    add_slices (b := 11600) (by decide) (by decide) sum40 slice11600 (by decide)
  have sum42 : computed 1104 12112 = 14997225971098546 :=
    add_slices (b := 11856) (by decide) (by decide) sum41 slice11856 (by decide)
  have sum43 : computed 1104 12368 = 15112732039327282 :=
    add_slices (b := 12112) (by decide) (by decide) sum42 slice12112 (by decide)
  have sum44 : computed 1104 12624 = 15261966536926214 :=
    add_slices (b := 12368) (by decide) (by decide) sum43 slice12368 (by decide)
  have sum45 : computed 1104 12880 = 15368343300328528 :=
    add_slices (b := 12624) (by decide) (by decide) sum44 slice12624 (by decide)
  have sum46 : computed 1104 13136 = 15498765537177039 :=
    add_slices (b := 12880) (by decide) (by decide) sum45 slice12880 (by decide)
  have sum47 : computed 1104 13392 = 15605375369337352 :=
    add_slices (b := 13136) (by decide) (by decide) sum46 slice13136 (by decide)
  have sum48 : computed 1104 13648 = 15710022492992538 :=
    add_slices (b := 13392) (by decide) (by decide) sum47 slice13392 (by decide)
  have sum49 : computed 1104 13904 = 15837181910853798 :=
    add_slices (b := 13648) (by decide) (by decide) sum48 slice13648 (by decide)
  have sum50 : computed 1104 14160 = 15933568545520332 :=
    add_slices (b := 13904) (by decide) (by decide) sum49 slice13904 (by decide)
  have sum51 : computed 1104 14416 = 16020199589607863 :=
    add_slices (b := 14160) (by decide) (by decide) sum50 slice14160 (by decide)
  have sum52 : computed 1104 14672 = 16132358910543933 :=
    add_slices (b := 14416) (by decide) (by decide) sum51 slice14416 (by decide)
  have sum53 : computed 1104 14928 = 16242474116429925 :=
    add_slices (b := 14672) (by decide) (by decide) sum52 slice14672 (by decide)
  have sum54 : computed 1104 15184 = 16335573615006876 :=
    add_slices (b := 14928) (by decide) (by decide) sum53 slice14928 (by decide)
  have sum55 : computed 1104 15440 = 16448905134342153 :=
    add_slices (b := 15184) (by decide) (by decide) sum54 slice15184 (by decide)
  have sum56 : computed 1104 15696 = 16549328940758750 :=
    add_slices (b := 15440) (by decide) (by decide) sum55 slice15440 (by decide)
  have sum57 : computed 1104 15952 = 16644267819087303 :=
    add_slices (b := 15696) (by decide) (by decide) sum56 slice15696 (by decide)
  have sum58 : computed 1104 16208 = 16730458286879258 :=
    add_slices (b := 15952) (by decide) (by decide) sum57 slice15952 (by decide)
  have sum59 : computed 1104 16464 = 16815226762785575 :=
    add_slices (b := 16208) (by decide) (by decide) sum58 slice16208 (by decide)
  have sum60 : computed 1104 16720 = 16898579745553276 :=
    add_slices (b := 16464) (by decide) (by decide) sum59 slice16464 (by decide)
  have sum61 : computed 1104 16976 = 16973763374275984 :=
    add_slices (b := 16720) (by decide) (by decide) sum60 slice16720 (by decide)
  have sum62 : computed 1104 17232 = 17063801018771806 :=
    add_slices (b := 16976) (by decide) (by decide) sum61 slice16976 (by decide)
  have sum63 : computed 1104 17488 = 17148847837619481 :=
    add_slices (b := 17232) (by decide) (by decide) sum62 slice17232 (by decide)
  have sum64 : computed 1104 17744 = 17226444548723718 :=
    add_slices (b := 17488) (by decide) (by decide) sum63 slice17488 (by decide)
  have sum65 : computed 1104 18000 = 17311552600349618 :=
    add_slices (b := 17744) (by decide) (by decide) sum64 slice17744 (by decide)
  have sum66 : computed 1104 18256 = 17395223947079332 :=
    add_slices (b := 18000) (by decide) (by decide) sum65 slice18000 (by decide)
  have sum67 : computed 1104 18512 = 17474509805231578 :=
    add_slices (b := 18256) (by decide) (by decide) sum66 slice18256 (by decide)
  have sum68 : computed 1104 18768 = 17538011973632967 :=
    add_slices (b := 18512) (by decide) (by decide) sum67 slice18512 (by decide)
  have sum69 : computed 1104 19024 = 17594780192300908 :=
    add_slices (b := 18768) (by decide) (by decide) sum68 slice18768 (by decide)
  have sum70 : computed 1104 19280 = 17664313446187680 :=
    add_slices (b := 19024) (by decide) (by decide) sum69 slice19024 (by decide)
  have sum71 : computed 1104 19536 = 17743405271494605 :=
    add_slices (b := 19280) (by decide) (by decide) sum70 slice19280 (by decide)
  have sum72 : computed 1104 19792 = 17807628206878631 :=
    add_slices (b := 19536) (by decide) (by decide) sum71 slice19536 (by decide)
  have sum73 : computed 1104 20048 = 17880879219324922 :=
    add_slices (b := 19792) (by decide) (by decide) sum72 slice19792 (by decide)
  have sum74 : computed 1104 20304 = 17947545485215119 :=
    add_slices (b := 20048) (by decide) (by decide) sum73 slice20048 (by decide)
  have sum75 : computed 1104 20560 = 18015439867665403 :=
    add_slices (b := 20304) (by decide) (by decide) sum74 slice20304 (by decide)
  have sum76 : computed 1104 20816 = 18074505819944222 :=
    add_slices (b := 20560) (by decide) (by decide) sum75 slice20560 (by decide)
  have sum77 : computed 1104 21072 = 18137232631138726 :=
    add_slices (b := 20816) (by decide) (by decide) sum76 slice20816 (by decide)
  have sum78 : computed 1104 21328 = 18196369621450225 :=
    add_slices (b := 21072) (by decide) (by decide) sum77 slice21072 (by decide)
  have sum79 : computed 1104 21584 = 18258916191933558 :=
    add_slices (b := 21328) (by decide) (by decide) sum78 slice21328 (by decide)
  have sum80 : computed 1104 21840 = 18320234980455210 :=
    add_slices (b := 21584) (by decide) (by decide) sum79 slice21584 (by decide)
  have sum81 : computed 1104 22096 = 18382231977376552 :=
    add_slices (b := 21840) (by decide) (by decide) sum80 slice21840 (by decide)
  have sum82 : computed 1104 22352 = 18436530733589201 :=
    add_slices (b := 22096) (by decide) (by decide) sum81 slice22096 (by decide)
  have sum83 : computed 1104 22608 = 18483305126271946 :=
    add_slices (b := 22352) (by decide) (by decide) sum82 slice22352 (by decide)
  have sum84 : computed 1104 22864 = 18543511106180185 :=
    add_slices (b := 22608) (by decide) (by decide) sum83 slice22608 (by decide)
  have sum85 : computed 1104 23120 = 18600106362779726 :=
    add_slices (b := 22864) (by decide) (by decide) sum84 slice22864 (by decide)
  have sum86 : computed 1104 23376 = 18649422802413227 :=
    add_slices (b := 23120) (by decide) (by decide) sum85 slice23120 (by decide)
  have sum87 : computed 1104 23632 = 18695623885438079 :=
    add_slices (b := 23376) (by decide) (by decide) sum86 slice23376 (by decide)
  have sum88 : computed 1104 23888 = 18746326610697040 :=
    add_slices (b := 23632) (by decide) (by decide) sum87 slice23632 (by decide)
  have sum89 : computed 1104 24144 = 18803130030652944 :=
    add_slices (b := 23888) (by decide) (by decide) sum88 slice23888 (by decide)
  have sum90 : computed 1104 24400 = 18838857525215732 :=
    add_slices (b := 24144) (by decide) (by decide) sum89 slice24144 (by decide)
  have sum91 : computed 1104 24656 = 18875540683772221 :=
    add_slices (b := 24400) (by decide) (by decide) sum90 slice24400 (by decide)
  have sum92 : computed 1104 24912 = 18914713361782151 :=
    add_slices (b := 24656) (by decide) (by decide) sum91 slice24656 (by decide)
  have sum93 : computed 1104 25168 = 18956198129325736 :=
    add_slices (b := 24912) (by decide) (by decide) sum92 slice24912 (by decide)
  have sum94 : computed 1104 25424 = 18998100794023326 :=
    add_slices (b := 25168) (by decide) (by decide) sum93 slice25168 (by decide)
  have sum95 : computed 1104 25680 = 19038684147990112 :=
    add_slices (b := 25424) (by decide) (by decide) sum94 slice25424 (by decide)
  have sum96 : computed 1104 25936 = 19075072221159328 :=
    add_slices (b := 25680) (by decide) (by decide) sum95 slice25680 (by decide)
  have sum97 : computed 1104 26192 = 19113452433626857 :=
    add_slices (b := 25936) (by decide) (by decide) sum96 slice25936 (by decide)
  have sum98 : computed 1104 26448 = 19150589787133242 :=
    add_slices (b := 26192) (by decide) (by decide) sum97 slice26192 (by decide)
  have sum99 : computed 1104 26704 = 19183568628838829 :=
    add_slices (b := 26448) (by decide) (by decide) sum98 slice26448 (by decide)
  have sum100 : computed 1104 26960 = 19221933200275251 :=
    add_slices (b := 26704) (by decide) (by decide) sum99 slice26704 (by decide)
  have sum101 : computed 1104 27216 = 19249928796335626 :=
    add_slices (b := 26960) (by decide) (by decide) sum100 slice26960 (by decide)
  have sum102 : computed 1104 27472 = 19275672936952154 :=
    add_slices (b := 27216) (by decide) (by decide) sum101 slice27216 (by decide)
  have sum103 : computed 1104 27728 = 19300466016411356 :=
    add_slices (b := 27472) (by decide) (by decide) sum102 slice27472 (by decide)
  have sum104 : computed 1104 27984 = 19336799040589456 :=
    add_slices (b := 27728) (by decide) (by decide) sum103 slice27728 (by decide)
  have sum105 : computed 1104 28240 = 19361794163205754 :=
    add_slices (b := 27984) (by decide) (by decide) sum104 slice27984 (by decide)
  have sum106 : computed 1104 28496 = 19384640870694701 :=
    add_slices (b := 28240) (by decide) (by decide) sum105 slice28240 (by decide)
  have sum107 : computed 1104 28752 = 19416323908286247 :=
    add_slices (b := 28496) (by decide) (by decide) sum106 slice28496 (by decide)
  have sum108 : computed 1104 29008 = 19436977210470569 :=
    add_slices (b := 28752) (by decide) (by decide) sum107 slice28752 (by decide)
  have sum109 : computed 1104 29264 = 19460924956360567 :=
    add_slices (b := 29008) (by decide) (by decide) sum108 slice29008 (by decide)
  have sum110 : computed 1104 29520 = 19481092974409548 :=
    add_slices (b := 29264) (by decide) (by decide) sum109 slice29264 (by decide)
  have sum111 : computed 1104 29776 = 19499375839809352 :=
    add_slices (b := 29520) (by decide) (by decide) sum110 slice29520 (by decide)
  have sum112 : computed 1104 30032 = 19515110765874122 :=
    add_slices (b := 29776) (by decide) (by decide) sum111 slice29776 (by decide)
  have sum113 : computed 1104 30288 = 19533245565833856 :=
    add_slices (b := 30032) (by decide) (by decide) sum112 slice30032 (by decide)
  have sum114 : computed 1104 30544 = 19548158804921353 :=
    add_slices (b := 30288) (by decide) (by decide) sum113 slice30288 (by decide)
  have sum115 : computed 1104 30800 = 19561263091147878 :=
    add_slices (b := 30544) (by decide) (by decide) sum114 slice30544 (by decide)
  have sum116 : computed 1104 31056 = 19575432396586789 :=
    add_slices (b := 30800) (by decide) (by decide) sum115 slice30800 (by decide)
  have sum117 : computed 1104 31312 = 19589670182297637 :=
    add_slices (b := 31056) (by decide) (by decide) sum116 slice31056 (by decide)
  have sum118 : computed 1104 31568 = 19599753060126740 :=
    add_slices (b := 31312) (by decide) (by decide) sum117 slice31312 (by decide)
  have sum119 : computed 1104 31824 = 19608752260032490 :=
    add_slices (b := 31568) (by decide) (by decide) sum118 slice31568 (by decide)
  have sum120 : computed 1104 32080 = 19616207004684807 :=
    add_slices (b := 31824) (by decide) (by decide) sum119 slice31824 (by decide)
  have sum121 : computed 1104 32336 = 19623759049031577 :=
    add_slices (b := 32080) (by decide) (by decide) sum120 slice32080 (by decide)
  have sum122 : computed 1104 32592 = 19630796584556989 :=
    add_slices (b := 32336) (by decide) (by decide) sum121 slice32336 (by decide)
  have sum123 : computed 1104 32848 = 19635147166409389 :=
    add_slices (b := 32592) (by decide) (by decide) sum122 slice32592 (by decide)
  have sum124 : computed 1104 33104 = 19638135871189545 :=
    add_slices (b := 32848) (by decide) (by decide) sum123 slice32848 (by decide)
  have sum125 : computed 1104 33360 = 19639866992306647 :=
    add_slices (b := 33104) (by decide) (by decide) sum124 slice33104 (by decide)
  have sum126 : computed 1104 33527 = 19640150579442868 :=
    add_slices (b := 33360) (by decide) (by decide) sum125 slice33360 (by decide)
  exact sum126

theorem prime_sum : primes (1123993716 : ℤ) = 31075921020992131 := by
  have partition := FourthMeissel.meissel (v := 1123993716) (r := 1103) (by decide)
  rw [sifted, semiprimes] at partition
  have exactSum : primePrefix 1123993716 = 31075921020992131 := by omega
  exact (cast_primePrefix 1123993716).symm.trans (by exact_mod_cast exactSum)

theorem cutoff_not_prime : ¬ (1123993716 : ℕ).Prime := by
  intro prime
  have even : 2 ∣ (1123993716 : ℕ) := ⟨561996858, rfl⟩
  rcases (Nat.dvd_prime prime).mp even with impossible | impossible <;> omega

theorem prime_sum_before : primes (1123993715 : ℤ) = 31075921020992131 := by
  have step : primePrefix 1123993716 = primePrefix 1123993715 := by
    change primePrefix (1123993715+1) = primePrefix 1123993715
    unfold primePrefix
    rw [Nat.primesLE_succ, if_neg (show ¬ (1123993715+1 : ℕ).Prime from cutoff_not_prime)]
  calc
    primes (1123993715 : ℤ) = (primePrefix 1123993715 : ℤ) := (cast_primePrefix 1123993715).symm
    _ = (primePrefix 1123993716 : ℤ) := congrArg (fun n : ℕ => (n : ℤ)) step.symm
    _ = primes (1123993716 : ℤ) := cast_primePrefix 1123993716
    _ = 31075921020992131 := prime_sum

theorem lower_bracket : others (1123993715 : ℤ) = 600605015220755339 ∧ others (1123993716 : ℤ) = 600605016344749055 := by
  have left := Progress.partition (1123993715 : ℤ)
  have right := Progress.partition (1123993716 : ℤ)
  rw [prime_sum_before] at left
  rw [prime_sum] at right
  have totalLeft := twice_total 1123993715
  have totalRight := twice_total 1123993716
  norm_num at totalLeft totalRight
  exact ⟨by omega, by omega⟩

theorem triangular_value : total (1095997277 : ℤ) = 600605016143706003 := by
  have twice := twice_total 1095997277
  norm_num at twice
  omega

theorem strict_bracket :
    others (1123993715 : ℤ) < total (1095997277 : ℤ) ∧ total (1095997277 : ℤ) < others (1123993716 : ℤ) := by
  rw [lower_bracket.1, lower_bracket.2, triangular_value]
  decide

private theorem others_monotone : Monotone others := by
  intro a b order
  unfold others
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z member
    obtain ⟨inInterval, keep⟩ := Finset.mem_filter.mp member
    obtain ⟨left, right⟩ := Finset.mem_Icc.mp inInterval
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨left, right.trans order⟩, keep⟩
  · intro z member _
    have positive := (Finset.mem_Icc.mp (Finset.mem_filter.mp member).1).1
    omega

/-- An open gap between adjacent lower cuts contains no nonprime prefix. -/
theorem strict_nonprime_gap {n x : ℤ} (lower : others n < x) (upper : x < others (n + 1)) :
    x ∉ nonprimeSums := by
  rintro ⟨b, _, eq⟩
  change x = others b at eq
  rcases le_or_gt b n with le | gt
  · have bound := others_monotone le
    omega
  · have bound := others_monotone (show n + 1 ≤ b by omega)
    omega

theorem no_nonprime_sum_in_interval {x : ℤ} (lower : 600605015220755339 < x) (upper : x < 600605016344749055) :
    x ∉ nonprimeSums := by
  apply strict_nonprime_gap (n := 1123993715)
  · rwa [lower_bracket.1]
  · change x < others (1123993716 : ℤ)
    rwa [lower_bracket.2]

theorem interval_disjoint : Disjoint (Set.Ioo (600605015220755339 : ℤ) 600605016344749055) nonprimeSums := by
  apply Set.disjoint_left.mpr
  intro x height
  exact no_nonprime_sum_in_interval height.1 height.2

theorem triangular_value_skipped : (600605016143706003 : ℤ) ∉ nonprimeSums :=
  no_nonprime_sum_in_interval (by decide) (by decide)

#print axioms prime_sum
#print axioms cutoff_not_prime
#print axioms prime_sum_before
#print axioms lower_bracket
#print axioms triangular_value
#print axioms strict_bracket
#print axioms interval_disjoint
#print axioms triangular_value_skipped

end OMA.S_mo_212985.UpperTriangleLowerCut
