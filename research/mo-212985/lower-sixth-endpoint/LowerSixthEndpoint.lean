import FifthRoughCorrect
import FourthSemiprimeEval

namespace OMA.S_mo_212985.LowerSixthEndpoint

open Progress FifthRough FourthMeissel BitSieve BitSieve.Certified.FourthCubeRows

set_option maxRecDepth 160000
set_option maxHeartbeats 0

private theorem branch0 : q0 (663430730 / 11) = 415716925177593 := by fourth_kernel_rfl
private theorem branch1 : q1 (663430730 / 13) = 270585035843667 := by fourth_kernel_rfl
private theorem branch2 : q2 (663430730 / 17) = 146059790736911 := by fourth_kernel_rfl
private theorem branch3 : q3 (663430730 / 19) = 110050564557983 := by fourth_kernel_rfl
private theorem branch4 : q4 (663430730 / 23) = 71148126246473 := by fourth_kernel_rfl
private theorem branch5 : q5 (663430730 / 29) = 42807239012336 := by fourth_kernel_rfl
private theorem branch6 : q6 (663430730 / 31) = 36170126234138 := by fourth_kernel_rfl
private theorem branch7 : q7 (663430730 / 37) = 24571515626630 := by fourth_kernel_rfl
private theorem branch8 : q8 (663430730 / 41) = 19470226565264 := by fourth_kernel_rfl
private theorem branch9 : q9 (663430730 / 43) = 17269482324907 := by fourth_kernel_rfl
private theorem branch10 : q10 (663430730 / 47) = 14118799294364 := by fourth_kernel_rfl
private theorem branch11 : q11 (663430730 / 53) = 10866422552975 := by fourth_kernel_rfl
private theorem branch12 : q12 (663430730 / 59) = 8602701093794 := by fourth_kernel_rfl
private theorem branch13 : q13 (663430730 / 61) = 7910709534637 := by fourth_kernel_rfl
private theorem branch14 : q14 (663430730 / 67) = 6448940146723 := by fourth_kernel_rfl
private theorem branch15 : q15 (663430730 / 71) = 5656542668182 := by fourth_kernel_rfl
private theorem branch16 : q16 (663430730 / 73) = 5275111314133 := by fourth_kernel_rfl
private theorem branch17 : q17 (663430730 / 79) = 4442291946626 := by fourth_kernel_rfl
private theorem branch18 : q18 (663430730 / 83) = 3973557908199 := by fourth_kernel_rfl
private theorem branch19 : q19 (663430730 / 89) = 3414436721379 := by fourth_kernel_rfl
private theorem branch20 : q20 (663430730 / 97) = 2842715168465 := by fourth_kernel_rfl
private theorem branch21 : q21 (663430730 / 101) = 2595486578752 := by fourth_kernel_rfl
private theorem branch22 : q22 (663430730 / 103) = 2471570104722 := by fourth_kernel_rfl
private theorem branch23 : q23 (663430730 / 107) = 2268779913104 := by fourth_kernel_rfl
private theorem branch24 : q24 (663430730 / 109) = 2166517821004 := by fourth_kernel_rfl
private theorem branch25 : q25 (663430730 / 113) = 1998284780562 := by fourth_kernel_rfl
private theorem branch26 : q26 (663430730 / 127) = 1569363243151 := by fourth_kernel_rfl
private theorem branch27 : q27 (663430730 / 131) = 1464106264185 := by fourth_kernel_rfl
private theorem branch28 : q28 (663430730 / 137) = 1329226984020 := by fourth_kernel_rfl
private theorem branch29 : q29 (663430730 / 139) = 1282456819037 := by fourth_kernel_rfl
private theorem branch30 : q30 (663430730 / 149) = 1109090555652 := by fourth_kernel_rfl
private theorem branch31 : q31 (663430730 / 151) = 1073201329424 := by fourth_kernel_rfl
private theorem branch32 : q32 (663430730 / 157) = 986916488427 := by fourth_kernel_rfl
private theorem branch33 : q33 (663430730 / 163) = 910150855033 := by fourth_kernel_rfl
private theorem branch34 : q34 (663430730 / 167) = 862098184992 := by fourth_kernel_rfl
private theorem branch35 : q35 (663430730 / 173) = 798760710420 := by fourth_kernel_rfl
private theorem branch36 : q36 (663430730 / 179) = 741990455933 := by fourth_kernel_rfl
private theorem branch37 : q37 (663430730 / 181) = 721692164743 := by fourth_kernel_rfl
private theorem branch38 : q38 (663430730 / 191) = 644752226293 := by fourth_kernel_rfl
private theorem branch39 : q39 (663430730 / 193) = 628110819959 := by fourth_kernel_rfl
private theorem branch40 : q40 (663430730 / 197) = 599618471509 := by fourth_kernel_rfl
private theorem branch41 : q41 (663430730 / 199) = 584603227168 := by fourth_kernel_rfl
private theorem branch42 : q42 (663430730 / 211) = 517129043613 := by fourth_kernel_rfl
private theorem branch43 : q43 (663430730 / 223) = 460620154429 := by fourth_kernel_rfl
private theorem branch44 : q44 (663430730 / 227) = 442375424982 := by fourth_kernel_rfl
private theorem branch45 : q45 (663430730 / 229) = 432622827842 := by fourth_kernel_rfl
private theorem branch46 : q46 (663430730 / 233) = 415904067113 := by fourth_kernel_rfl
private theorem branch47 : q47 (663430730 / 239) = 393356472275 := by fourth_kernel_rfl
private theorem branch48 : q48 (663430730 / 241) = 385035143689 := by fourth_kernel_rfl
private theorem branch49 : q49 (663430730 / 251) = 353234174630 := by fourth_kernel_rfl
private theorem branch50 : q50 (663430730 / 257) = 335350652936 := by fourth_kernel_rfl
private theorem branch51 : q51 (663430730 / 263) = 318639889632 := by fourth_kernel_rfl
private theorem branch52 : q52 (663430730 / 269) = 303234848499 := by fourth_kernel_rfl
private theorem branch53 : q53 (663430730 / 271) = 297446136045 := by fourth_kernel_rfl
private theorem branch54 : q54 (663430730 / 277) = 283385824571 := by fourth_kernel_rfl
private theorem branch55 : q55 (663430730 / 281) = 274177013870 := by fourth_kernel_rfl
private theorem branch56 : q56 (663430730 / 283) = 269187589974 := by fourth_kernel_rfl
private theorem branch57 : q57 (663430730 / 293) = 249962772004 := by fourth_kernel_rfl
private theorem branch58 : q58 (663430730 / 307) = 226648090382 := by fourth_kernel_rfl
private theorem branch59 : q59 (663430730 / 311) = 219911135851 := by fourth_kernel_rfl
private theorem branch60 : q60 (663430730 / 313) = 216194541470 := by fourth_kernel_rfl
private theorem branch61 : q61 (663430730 / 317) = 209921806714 := by fourth_kernel_rfl
private theorem branch62 : q62 (663430730 / 331) = 191590986157 := by fourth_kernel_rfl
private theorem branch63 : q63 (663430730 / 337) = 184076364372 := by fourth_kernel_rfl
private theorem branch64 : q64 (663430730 / 347) = 172872484335 := by fourth_kernel_rfl
private theorem branch65 : q65 (663430730 / 349) = 170248347893 := by fourth_kernel_rfl
private theorem branch66 : q66 (663430730 / 353) = 165770195006 := by fourth_kernel_rfl
private theorem branch67 : q67 (663430730 / 359) = 159583919504 := by fourth_kernel_rfl
private theorem branch68 : q68 (663430730 / 367) = 152037396909 := by fourth_kernel_rfl
private theorem branch69 : q69 (663430730 / 373) = 146628813206 := by fourth_kernel_rfl
private theorem branch70 : q70 (663430730 / 379) = 141464241365 := by fourth_kernel_rfl
private theorem branch71 : q71 (663430730 / 383) = 137993576779 := by fourth_kernel_rfl
private theorem branch72 : q72 (663430730 / 389) = 133293059343 := by fourth_kernel_rfl
private theorem branch73 : q73 (663430730 / 397) = 127450113753 := by fourth_kernel_rfl
private theorem branch74 : q74 (663430730 / 401) = 124436890728 := by fourth_kernel_rfl
private theorem branch75 : q75 (663430730 / 409) = 119119920727 := by fourth_kernel_rfl
private theorem branch76 : q76 (663430730 / 419) = 113056706078 := by fourth_kernel_rfl
private theorem branch77 : q77 (663430730 / 421) = 111611011431 := by fourth_kernel_rfl
private theorem branch78 : q78 (663430730 / 431) = 106065078646 := by fourth_kernel_rfl
private theorem branch79 : q79 (663430730 / 433) = 104727304388 := by fourth_kernel_rfl
private theorem branch80 : q80 (663430730 / 439) = 101540824571 := by fourth_kernel_rfl
private theorem branch81 : q81 (663430730 / 443) = 99346701622 := by fourth_kernel_rfl
private theorem branch82 : q82 (663430730 / 449) = 96337897516 := by fourth_kernel_rfl
private theorem branch83 : q83 (663430730 / 457) = 92655121913 := by fourth_kernel_rfl
private theorem branch84 : q84 (663430730 / 461) = 90752000955 := by fourth_kernel_rfl
private theorem branch85 : q85 (663430730 / 463) = 89656993153 := by fourth_kernel_rfl
private theorem branch86 : q86 (663430730 / 467) = 87811501749 := by fourth_kernel_rfl
private theorem branch87 : q87 (663430730 / 479) = 83162403502 := by fourth_kernel_rfl
private theorem branch88 : q88 (663430730 / 487) = 80132248827 := by fourth_kernel_rfl
private theorem branch89 : q89 (663430730 / 491) = 78577377604 := by fourth_kernel_rfl
private theorem branch90 : q90 (663430730 / 499) = 75804839879 := by fourth_kernel_rfl
private theorem branch91 : q91 (663430730 / 503) = 74369181196 := by fourth_kernel_rfl
private theorem branch92 : q92 (663430730 / 509) = 72388015634 := by fourth_kernel_rfl
private theorem branch93 : q93 (663430730 / 521) = 68841760388 := by fourth_kernel_rfl
private theorem branch94 : q94 (663430730 / 523) = 68101821545 := by fourth_kernel_rfl
private theorem branch95 : q95 (663430730 / 541) = 63400418012 := by fourth_kernel_rfl
private theorem branch96 : q96 (663430730 / 547) = 61817900683 := by fourth_kernel_rfl
private theorem branch97 : q97 (663430730 / 557) = 59436875965 := by fourth_kernel_rfl
private theorem branch98 : q98 (663430730 / 563) = 57975952280 := by fourth_kernel_rfl
private theorem branch99 : q99 (663430730 / 569) = 56585955348 := by fourth_kernel_rfl
private theorem branch100 : q100 (663430730 / 571) = 56025231031 := by fourth_kernel_rfl
private theorem branch101 : q101 (663430730 / 577) = 54675368764 := by fourth_kernel_rfl
private theorem branch102 : q102 (663430730 / 587) = 52675318884 := by fourth_kernel_rfl
private theorem branch103 : q103 (663430730 / 593) = 51465360691 := by fourth_kernel_rfl
private theorem branch104 : q104 (663430730 / 599) = 50295404334 := by fourth_kernel_rfl
private theorem branch105 : q105 (663430730 / 601) = 49821420136 := by fourth_kernel_rfl
private theorem branch106 : q106 (663430730 / 607) = 48685173430 := by fourth_kernel_rfl
private theorem branch107 : q107 (663430730 / 613) = 47615618618 := by fourth_kernel_rfl
private theorem branch108 : q108 (663430730 / 617) = 46859405211 := by fourth_kernel_rfl
private theorem branch109 : q109 (663430730 / 619) = 46443037795 := by fourth_kernel_rfl
private theorem branch110 : q110 (663430730 / 631) = 44551116261 := by fourth_kernel_rfl
private theorem branch111 : q111 (663430730 / 641) = 43065195875 := by fourth_kernel_rfl
private theorem branch112 : q112 (663430730 / 643) = 42692661464 := by fourth_kernel_rfl
private theorem branch113 : q113 (663430730 / 647) = 42066453880 := by fourth_kernel_rfl
private theorem branch114 : q114 (663430730 / 653) = 41183854904 := by fourth_kernel_rfl
private theorem branch115 : q115 (663430730 / 659) = 40335370994 := by fourth_kernel_rfl
private theorem branch116 : q116 (663430730 / 661) = 39992718704 := by fourth_kernel_rfl
private theorem branch117 : q117 (663430730 / 673) = 38467115523 := by fourth_kernel_rfl
private theorem branch118 : q118 (663430730 / 677) = 37942624147 := by fourth_kernel_rfl
private theorem branch119 : q119 (663430730 / 683) = 37214643158 := by fourth_kernel_rfl
private theorem branch120 : q120 (663430730 / 691) = 36261333154 := by fourth_kernel_rfl
private theorem branch121 : q121 (663430730 / 701) = 35180881002 := by fourth_kernel_rfl
private theorem branch122 : q122 (663430730 / 709) = 34327479775 := by fourth_kernel_rfl
private theorem branch123 : q123 (663430730 / 719) = 33305336853 := by fourth_kernel_rfl
private theorem branch124 : q124 (663430730 / 727) = 32530602171 := by fourth_kernel_rfl
private theorem branch125 : q125 (663430730 / 733) = 31917311316 := by fourth_kernel_rfl
private theorem branch126 : q126 (663430730 / 739) = 31359130106 := by fourth_kernel_rfl
private theorem branch127 : q127 (663430730 / 743) = 30971959718 := by fourth_kernel_rfl
private theorem branch128 : q128 (663430730 / 751) = 30266292583 := by fourth_kernel_rfl
private theorem branch129 : q129 (663430730 / 757) = 29747216718 := by fourth_kernel_rfl
private theorem branch130 : q130 (663430730 / 761) = 29388834524 := by fourth_kernel_rfl
private theorem branch131 : q131 (663430730 / 769) = 28739329714 := by fourth_kernel_rfl
private theorem branch132 : q132 (663430730 / 773) = 28397610493 := by fourth_kernel_rfl
private theorem branch133 : q133 (663430730 / 787) = 27373305394 := by fourth_kernel_rfl
private theorem branch134 : q134 (663430730 / 797) = 26669906871 := by fourth_kernel_rfl
private theorem branch135 : q135 (663430730 / 809) = 25849660194 := by fourth_kernel_rfl
private theorem branch136 : q136 (663430730 / 811) = 25704087995 := by fourth_kernel_rfl
private theorem branch137 : q137 (663430730 / 821) = 25069778932 := by fourth_kernel_rfl
private theorem branch138 : q138 (663430730 / 823) = 24944009814 := by fourth_kernel_rfl
private theorem branch139 : q139 (663430730 / 827) = 24687357555 := by fourth_kernel_rfl
private theorem branch140 : q140 (663430730 / 829) = 24551600720 := by fourth_kernel_rfl
private theorem branch141 : q141 (663430730 / 839) = 23966319093 := by fourth_kernel_rfl
private theorem branch142 : q142 (663430730 / 853) = 23188160074 := by fourth_kernel_rfl
private theorem branch143 : q143 (663430730 / 857) = 22978142241 := by fourth_kernel_rfl
private theorem branch144 : q144 (663430730 / 859) = 22866974275 := by fourth_kernel_rfl
private theorem branch145 : q145 (663430730 / 863) = 22656739528 := by fourth_kernel_rfl
private theorem branch146 : q146 (663430730 / 877) = 21952063156 := by fourth_kernel_rfl
private theorem branch147 : q147 (663430730 / 881) = 21761866630 := by fourth_kernel_rfl
private theorem branch148 : q148 (663430730 / 883) = 21663330565 := by fourth_kernel_rfl
private theorem branch149 : q149 (663430730 / 887) = 21474415135 := by fourth_kernel_rfl
private theorem branch150 : q150 (663430730 / 907) = 20589896331 := by fourth_kernel_rfl
private theorem branch151 : q151 (663430730 / 911) = 20415468358 := by fourth_kernel_rfl
private theorem branch152 : q152 (663430730 / 919) = 20071814458 := by fourth_kernel_rfl
private theorem branch153 : q153 (663430730 / 929) = 19665390746 := by fourth_kernel_rfl
private theorem branch154 : q154 (663430730 / 937) = 19342573628 := by fourth_kernel_rfl
private theorem branch155 : q155 (663430730 / 941) = 19182885582 := by fourth_kernel_rfl
private theorem branch156 : q156 (663430730 / 947) = 18938997181 := by fourth_kernel_rfl
private theorem branch157 : q157 (663430730 / 953) = 18718329885 := by fourth_kernel_rfl
private theorem branch158 : q158 (663430730 / 967) = 18197911228 := by fourth_kernel_rfl
private theorem branch159 : q159 (663430730 / 971) = 18047975129 := by fourth_kernel_rfl
private theorem branch160 : q160 (663430730 / 977) = 17834811862 := by fourth_kernel_rfl
private theorem branch161 : q161 (663430730 / 983) = 17629681247 := by fourth_kernel_rfl
private theorem branch162 : q162 (663430730 / 991) = 17353412192 := by fourth_kernel_rfl
private theorem branch163 : q163 (663430730 / 997) = 17161855405 := by fourth_kernel_rfl
private theorem branch164 : q164 (663430730 / 1009) = 16764278000 := by fourth_kernel_rfl
private theorem branch165 : q165 (663430730 / 1013) = 16640253471 := by fourth_kernel_rfl
private theorem branch166 : q166 (663430730 / 1019) = 16446966173 := by fourth_kernel_rfl
private theorem branch167 : q167 (663430730 / 1021) = 16392332361 := by fourth_kernel_rfl
private theorem branch168 : q168 (663430730 / 1031) = 16076130824 := by fourth_kernel_rfl
private theorem branch169 : q169 (663430730 / 1033) = 16023414066 := by fourth_kernel_rfl
private theorem branch170 : q170 (663430730 / 1039) = 15853694575 := by fourth_kernel_rfl
private theorem branch171 : q171 (663430730 / 1049) = 15567105140 := by fourth_kernel_rfl
private theorem branch172 : q172 (663430730 / 1051) = 15502657688 := by fourth_kernel_rfl
private theorem branch173 : q173 (663430730 / 1061) = 15241920027 := by fourth_kernel_rfl
private theorem branch174 : q174 (663430730 / 1063) = 15184448675 := by fourth_kernel_rfl
private theorem branch175 : q175 (663430730 / 1069) = 15024499756 := by fourth_kernel_rfl
private theorem branch176 : q176 (663430730 / 1087) = 14545057767 := by fourth_kernel_rfl
private theorem branch177 : q177 (663430730 / 1091) = 14440279555 := by fourth_kernel_rfl
private theorem branch178 : q178 (663430730 / 1093) = 14389249765 := by fourth_kernel_rfl
private theorem branch179 : q179 (663430730 / 1097) = 14289888989 := by fourth_kernel_rfl
private theorem branch180 : q180 (663430730 / 1103) = 14140312307 := by fourth_kernel_rfl

private theorem sifted : LegendreSieve.S 663430730 1104 = 17688752606989182 := by
  have state0 : q0 663430730 = 50301753253934717 := by fourth_kernel_rfl
  have state1 : q1 663430730 = 45728867076981381 := by
    simp only [q1, if_neg (by decide : ¬ 663430730 < 121), state0, branch0]
  have state2 : q2 663430730 = 42211261611014074 := by
    simp only [q2, if_neg (by decide : ¬ 663430730 < 169), state1, branch1]
  have state3 : q3 663430730 = 39728245168487284 := by
    simp only [q3, if_neg (by decide : ¬ 663430730 < 289), state2, branch2]
  have state4 : q4 663430730 = 37637284441886709 := by
    simp only [q4, if_neg (by decide : ¬ 663430730 < 361), state3, branch3]
  have state5 : q5 663430730 = 36000877538219601 := by
    simp only [q5, if_neg (by decide : ¬ 663430730 < 529), state4, branch4]
  have state6 : q6 663430730 = 34759467606864757 := by
    simp only [q6, if_neg (by decide : ¬ 663430730 < 841), state5, branch5]
  have state7 : q7 663430730 = 33638193693610478 := by
    simp only [q7, if_neg (by decide : ¬ 663430730 < 961), state6, branch6]
  have state8 : q8 663430730 = 32729047615431088 := by
    simp only [q8, if_neg (by decide : ¬ 663430730 < 1369), state7, branch7]
  have state9 : q9 663430730 = 31930768326263341 := by
    simp only [q9, if_neg (by decide : ¬ 663430730 < 1681), state8, branch8]
  have state10 : q10 663430730 = 31188180586302574 := by
    simp only [q10, if_neg (by decide : ¬ 663430730 < 1849), state9, branch9]
  have state11 : q11 663430730 = 30524597019480673 := by
    simp only [q11, if_neg (by decide : ¬ 663430730 < 2209), state10, branch10]
  have state12 : q12 663430730 = 29948676624190382 := by
    simp only [q12, if_neg (by decide : ¬ 663430730 < 2809), state11, branch11]
  have state13 : q13 663430730 = 29441117259679015 := by
    simp only [q13, if_neg (by decide : ¬ 663430730 < 3481), state12, branch12]
  have state14 : q14 663430730 = 28958563978092998 := by
    simp only [q14, if_neg (by decide : ¬ 663430730 < 3721), state13, branch13]
  have state15 : q15 663430730 = 28526484988296124 := by
    simp only [q15, if_neg (by decide : ¬ 663430730 < 4489), state14, branch14]
  have state16 : q16 663430730 = 28124870458895530 := by
    simp only [q16, if_neg (by decide : ¬ 663430730 < 5041), state15, branch15]
  have state17 : q17 663430730 = 27739787333010468 := by
    simp only [q17, if_neg (by decide : ¬ 663430730 < 5329), state16, branch16]
  have state18 : q18 663430730 = 27388846269283262 := by
    simp only [q18, if_neg (by decide : ¬ 663430730 < 6241), state17, branch17]
  have state19 : q19 663430730 = 27059040962968398 := by
    simp only [q19, if_neg (by decide : ¬ 663430730 < 6889), state18, branch18]
  have state20 : q20 663430730 = 26755156094843453 := by
    simp only [q20, if_neg (by decide : ¬ 663430730 < 7921), state19, branch19]
  have state21 : q21 663430730 = 26479412723595759 := by
    simp only [q21, if_neg (by decide : ¬ 663430730 < 9409), state20, branch20]
  have state22 : q22 663430730 = 26217268579248867 := by
    simp only [q22, if_neg (by decide : ¬ 663430730 < 10201), state21, branch21]
  have state23 : q23 663430730 = 25962696858582084 := by
    simp only [q23, if_neg (by decide : ¬ 663430730 < 10609), state22, branch22]
  have state24 : q24 663430730 = 25719937408015204 := by
    simp only [q24, if_neg (by decide : ¬ 663430730 < 11449), state23, branch23]
  have state25 : q25 663430730 = 25483786965675207 := by
    simp only [q25, if_neg (by decide : ¬ 663430730 < 11881), state24, branch24]
  have state26 : q26 663430730 = 25257980785638941 := by
    simp only [q26, if_neg (by decide : ¬ 663430730 < 12769), state25, branch25]
  have state27 : q27 663430730 = 25058671653961075 := by
    simp only [q27, if_neg (by decide : ¬ 663430730 < 16129), state26, branch26]
  have state28 : q28 663430730 = 24866873733578160 := by
    simp only [q28, if_neg (by decide : ¬ 663430730 < 17161), state27, branch27]
  have state29 : q29 663430730 = 24684769637021007 := by
    simp only [q29, if_neg (by decide : ¬ 663430730 < 18769), state28, branch28]
  have state30 : q30 663430730 = 24506508139451196 := by
    simp only [q30, if_neg (by decide : ¬ 663430730 < 19321), state29, branch29]
  have state31 : q31 663430730 = 24341253646975971 := by
    simp only [q31, if_neg (by decide : ¬ 663430730 < 22201), state30, branch30]
  have state32 : q32 663430730 = 24179200246576623 := by
    simp only [q32, if_neg (by decide : ¬ 663430730 < 22801), state31, branch31]
  have state33 : q33 663430730 = 24024254358274623 := by
    simp only [q33, if_neg (by decide : ¬ 663430730 < 24649), state32, branch32]
  have state34 : q34 663430730 = 23875899769325436 := by
    simp only [q34, if_neg (by decide : ¬ 663430730 < 26569), state33, branch33]
  have state35 : q35 663430730 = 23731929372890521 := by
    simp only [q35, if_neg (by decide : ¬ 663430730 < 27889), state34, branch34]
  have state36 : q36 663430730 = 23593743770491983 := by
    simp only [q36, if_neg (by decide : ¬ 663430730 < 29929), state35, branch35]
  have state37 : q37 663430730 = 23460927479432549 := by
    simp only [q37, if_neg (by decide : ¬ 663430730 < 32041), state36, branch36]
  have state38 : q38 663430730 = 23330301198205212 := by
    simp only [q38, if_neg (by decide : ¬ 663430730 < 32761), state37, branch37]
  have state39 : q39 663430730 = 23207153523641626 := by
    simp only [q39, if_neg (by decide : ¬ 663430730 < 36481), state38, branch38]
  have state40 : q40 663430730 = 23085928136091673 := by
    simp only [q40, if_neg (by decide : ¬ 663430730 < 37249), state39, branch39]
  have state41 : q41 663430730 = 22967803297959107 := by
    simp only [q41, if_neg (by decide : ¬ 663430730 < 38809), state40, branch40]
  have state42 : q42 663430730 = 22851467256554247 := by
    simp only [q42, if_neg (by decide : ¬ 663430730 < 39601), state41, branch41]
  have state43 : q43 663430730 = 22742353029243801 := by
    simp only [q43, if_neg (by decide : ¬ 663430730 < 44521), state42, branch42]
  have state44 : q44 663430730 = 22639634735795808 := by
    simp only [q44, if_neg (by decide : ¬ 663430730 < 49729), state43, branch43]
  have state45 : q45 663430730 = 22539215515382941 := by
    simp only [q45, if_neg (by decide : ¬ 663430730 < 51529), state44, branch44]
  have state46 : q46 663430730 = 22440144888926475 := by
    simp only [q46, if_neg (by decide : ¬ 663430730 < 52441), state45, branch45]
  have state47 : q47 663430730 = 22343239242481407 := by
    simp only [q47, if_neg (by decide : ¬ 663430730 < 54289), state46, branch46]
  have state48 : q48 663430730 = 22249227046886332 := by
    simp only [q48, if_neg (by decide : ¬ 663430730 < 57121), state47, branch47]
  have state49 : q49 663430730 = 22156433578604232 := by
    simp only [q49, if_neg (by decide : ¬ 663430730 < 58081), state48, branch48]
  have state50 : q50 663430730 = 22067771802235432 := by
    simp only [q50, if_neg (by decide : ¬ 663430730 < 63001), state49, branch49]
  have state51 : q51 663430730 = 21981586685993697 := by
    simp only [q51, if_neg (by decide : ¬ 663430730 < 66049), state50, branch50]
  have state52 : q52 663430730 = 21897784396687375 := by
    simp only [q52, if_neg (by decide : ¬ 663430730 < 69169), state51, branch51]
  have state53 : q53 663430730 = 21816214224216813 := by
    simp only [q53, if_neg (by decide : ¬ 663430730 < 72361), state52, branch52]
  have state54 : q54 663430730 = 21735606323210388 := by
    simp only [q54, if_neg (by decide : ¬ 663430730 < 73441), state53, branch53]
  have state55 : q55 663430730 = 21657108451782278 := by
    simp only [q55, if_neg (by decide : ¬ 663430730 < 76729), state54, branch54]
  have state56 : q56 663430730 = 21580064712969266 := by
    simp only [q56, if_neg (by decide : ¬ 663430730 < 78961), state55, branch55]
  have state57 : q57 663430730 = 21503884627185441 := by
    simp only [q57, if_neg (by decide : ¬ 663430730 < 80089), state56, branch56]
  have state58 : q58 663430730 = 21430645537326995 := by
    simp only [q58, if_neg (by decide : ¬ 663430730 < 85849), state57, branch57]
  have state59 : q59 663430730 = 21361064576120146 := by
    simp only [q59, if_neg (by decide : ¬ 663430730 < 94249), state58, branch58]
  have state60 : q60 663430730 = 21292672215539487 := by
    simp only [q60, if_neg (by decide : ¬ 663430730 < 96721), state59, branch59]
  have state61 : q61 663430730 = 21225003326842886 := by
    simp only [q61, if_neg (by decide : ¬ 663430730 < 97969), state60, branch60]
  have state62 : q62 663430730 = 21158458117032850 := by
    simp only [q62, if_neg (by decide : ¬ 663430730 < 100489), state61, branch61]
  have state63 : q63 663430730 = 21095041503766996 := by
    simp only [q63, if_neg (by decide : ¬ 663430730 < 109561), state62, branch62]
  have state64 : q64 663430730 = 21033007772294430 := by
    simp only [q64, if_neg (by decide : ¬ 663430730 < 113569), state63, branch63]
  have state65 : q65 663430730 = 20973021023766462 := by
    simp only [q65, if_neg (by decide : ¬ 663430730 < 120409), state64, branch64]
  have state66 : q66 663430730 = 20913604354029567 := by
    simp only [q66, if_neg (by decide : ¬ 663430730 < 121801), state65, branch65]
  have state67 : q67 663430730 = 20855087479035560 := by
    simp only [q67, if_neg (by decide : ¬ 663430730 < 124609), state66, branch66]
  have state68 : q68 663430730 = 20797796855968784 := by
    simp only [q68, if_neg (by decide : ¬ 663430730 < 128881), state67, branch67]
  have state69 : q69 663430730 = 20741999135560014 := by
    simp only [q69, if_neg (by decide : ¬ 663430730 < 134689), state68, branch68]
  have state70 : q70 663430730 = 20687306592697494 := by
    simp only [q70, if_neg (by decide : ¬ 663430730 < 139129), state69, branch69]
  have state71 : q71 663430730 = 20633691649896640 := by
    simp only [q71, if_neg (by decide : ¬ 663430730 < 143641), state70, branch70]
  have state72 : q72 663430730 = 20580840114861277 := by
    simp only [q72, if_neg (by decide : ¬ 663430730 < 146689), state71, branch71]
  have state73 : q73 663430730 = 20528989119873139 := by
    simp only [q73, if_neg (by decide : ¬ 663430730 < 151321), state72, branch72]
  have state74 : q74 663430730 = 20478391430068728 := by
    simp only [q74, if_neg (by decide : ¬ 663430730 < 157609), state73, branch73]
  have state75 : q75 663430730 = 20428492242455487 := by
    simp only [q75, if_neg (by decide : ¬ 663430730 < 160801), state74, branch74]
  have state76 : q76 663430730 = 20379772200721936 := by
    simp only [q76, if_neg (by decide : ¬ 663430730 < 167281), state75, branch75]
  have state77 : q77 663430730 = 20332401447033297 := by
    simp only [q77, if_neg (by decide : ¬ 663430730 < 175561), state76, branch76]
  have state78 : q78 663430730 = 20285413217584682 := by
    simp only [q78, if_neg (by decide : ¬ 663430730 < 177241), state77, branch77]
  have state79 : q79 663430730 = 20239699175384703 := by
    simp only [q79, if_neg (by decide : ¬ 663430730 < 185761), state78, branch78]
  have state80 : q80 663430730 = 20194352259498843 := by
    simp only [q80, if_neg (by decide : ¬ 663430730 < 187489), state79, branch79]
  have state81 : q81 663430730 = 20149775844712213 := by
    simp only [q81, if_neg (by decide : ¬ 663430730 < 192721), state80, branch80]
  have state82 : q82 663430730 = 20105765263353787 := by
    simp only [q82, if_neg (by decide : ¬ 663430730 < 196249), state81, branch81]
  have state83 : q83 663430730 = 20062509555129170 := by
    simp only [q83, if_neg (by decide : ¬ 663430730 < 201601), state82, branch82]
  have state84 : q84 663430730 = 20020166172518453 := by
    simp only [q84, if_neg (by decide : ¬ 663430730 < 208849), state83, branch83]
  have state85 : q85 663430730 = 19978329508463327 := by
    simp only [q85, if_neg (by decide : ¬ 663430730 < 212521), state84, branch84]
  have state86 : q86 663430730 = 19936818329268438 := by
    simp only [q86, if_neg (by decide : ¬ 663430730 < 214369), state85, branch85]
  have state87 : q87 663430730 = 19895810366877426 := by
    simp only [q87, if_neg (by decide : ¬ 663430730 < 218089), state86, branch86]
  have state88 : q88 663430730 = 19855975584978788 := by
    simp only [q88, if_neg (by decide : ¬ 663430730 < 229441), state87, branch87]
  have state89 : q89 663430730 = 19816951189568772 := by
    simp only [q89, if_neg (by decide : ¬ 663430730 < 237169), state88, branch88]
  have state90 : q90 663430730 = 19778369707253294 := by
    simp only [q90, if_neg (by decide : ¬ 663430730 < 241081), state89, branch89]
  have state91 : q91 663430730 = 19740543102651136 := by
    simp only [q91, if_neg (by decide : ¬ 663430730 < 249001), state90, branch90]
  have state92 : q92 663430730 = 19703135415342156 := by
    simp only [q92, if_neg (by decide : ¬ 663430730 < 253009), state91, branch91]
  have state93 : q93 663430730 = 19666289926602301 := by
    simp only [q93, if_neg (by decide : ¬ 663430730 < 259081), state92, branch92]
  have state94 : q94 663430730 = 19630423381187661 := by
    simp only [q94, if_neg (by decide : ¬ 663430730 < 271441), state93, branch93]
  have state95 : q95 663430730 = 19594806140584713 := by
    simp only [q95, if_neg (by decide : ¬ 663430730 < 273529), state94, branch94]
  have state96 : q96 663430730 = 19560506527203493 := by
    simp only [q96, if_neg (by decide : ¬ 663430730 < 292681), state95, branch95]
  have state97 : q97 663430730 = 19526692148730643 := by
    simp only [q97, if_neg (by decide : ¬ 663430730 < 299209), state96, branch96]
  have state98 : q98 663430730 = 19493585822564898 := by
    simp only [q98, if_neg (by decide : ¬ 663430730 < 310249), state97, branch97]
  have state99 : q99 663430730 = 19460945375639689 := by
    simp only [q99, if_neg (by decide : ¬ 663430730 < 316969), state98, branch98]
  have state100 : q100 663430730 = 19428747981726877 := by
    simp only [q100, if_neg (by decide : ¬ 663430730 < 323761), state99, branch99]
  have state101 : q101 663430730 = 19396757589864875 := by
    simp only [q101, if_neg (by decide : ¬ 663430730 < 326041), state100, branch100]
  have state102 : q102 663430730 = 19365209917632427 := by
    simp only [q102, if_neg (by decide : ¬ 663430730 < 332929), state101, branch101]
  have state103 : q103 663430730 = 19334289521599998 := by
    simp only [q103, if_neg (by decide : ¬ 663430730 < 344569), state102, branch102]
  have state104 : q104 663430730 = 19303770579375907 := by
    simp only [q104, if_neg (by decide : ¬ 663430730 < 351649), state103, branch103]
  have state105 : q105 663430730 = 19273643649369344 := by
    simp only [q105, if_neg (by decide : ¬ 663430730 < 358801), state104, branch104]
  have state106 : q106 663430730 = 19243700993474504 := by
    simp only [q106, if_neg (by decide : ¬ 663430730 < 361201), state105, branch105]
  have state107 : q107 663430730 = 19214149111349973 := by
    simp only [q107, if_neg (by decide : ¬ 663430730 < 368449), state106, branch106]
  have state108 : q108 663430730 = 19184960755836091 := by
    simp only [q108, if_neg (by decide : ¬ 663430730 < 375769), state107, branch107]
  have state109 : q109 663430730 = 19156048522020093 := by
    simp only [q109, if_neg (by decide : ¬ 663430730 < 380689), state108, branch108]
  have state110 : q110 663430730 = 19127300301268334 := by
    simp only [q110, if_neg (by decide : ¬ 663430730 < 383161), state109, branch109]
  have state111 : q111 663430730 = 19099188567322386 := by
    simp only [q111, if_neg (by decide : ¬ 663430730 < 398161), state110, branch110]
  have state112 : q112 663430730 = 19071583797909255 := by
    simp only [q112, if_neg (by decide : ¬ 663430730 < 410881), state111, branch111]
  have state113 : q113 663430730 = 19044132438208778 := by
    simp only [q113, if_neg (by decide : ¬ 663430730 < 413449), state112, branch112]
  have state114 : q114 663430730 = 19016915464719814 := by
    simp only [q114, if_neg (by decide : ¬ 663430730 < 418609), state113, branch113]
  have state115 : q115 663430730 = 18990022430266997 := by
    simp only [q115, if_neg (by decide : ¬ 663430730 < 426409), state114, branch114]
  have state116 : q116 663430730 = 18963441444221263 := by
    simp only [q116, if_neg (by decide : ¬ 663430730 < 434281), state115, branch115]
  have state117 : q117 663430730 = 18937006281103966 := by
    simp only [q117, if_neg (by decide : ¬ 663430730 < 436921), state116, branch116]
  have state118 : q118 663430730 = 18911117937182611 := by
    simp only [q118, if_neg (by decide : ¬ 663430730 < 452929), state117, branch117]
  have state119 : q119 663430730 = 18885430806063889 := by
    simp only [q119, if_neg (by decide : ¬ 663430730 < 458329), state118, branch118]
  have state120 : q120 663430730 = 18860013230903529 := by
    simp only [q120, if_neg (by decide : ¬ 663430730 < 466489), state119, branch119]
  have state121 : q121 663430730 = 18834956676588526 := by
    simp only [q121, if_neg (by decide : ¬ 663430730 < 477481), state120, branch120]
  have state122 : q122 663430730 = 18810294906774136 := by
    simp only [q122, if_neg (by decide : ¬ 663430730 < 491401), state121, branch121]
  have state123 : q123 663430730 = 18785956752195578 := by
    simp only [q123, if_neg (by decide : ¬ 663430730 < 502681), state122, branch122]
  have state124 : q124 663430730 = 18762010244493089 := by
    simp only [q124, if_neg (by decide : ¬ 663430730 < 516961), state123, branch123]
  have state125 : q125 663430730 = 18738360527060479 := by
    simp only [q125, if_neg (by decide : ¬ 663430730 < 528529), state124, branch124]
  have state126 : q126 663430730 = 18714965168994895 := by
    simp only [q126, if_neg (by decide : ¬ 663430730 < 537289), state125, branch125]
  have state127 : q127 663430730 = 18691790803772100 := by
    simp only [q127, if_neg (by decide : ¬ 663430730 < 546121), state126, branch126]
  have state128 : q128 663430730 = 18668778670349046 := by
    simp only [q128, if_neg (by decide : ¬ 663430730 < 552049), state127, branch127]
  have state129 : q129 663430730 = 18646048718176146 := by
    simp only [q129, if_neg (by decide : ¬ 663430730 < 564001), state128, branch128]
  have state130 : q130 663430730 = 18623530109514158 := by
    simp only [q130, if_neg (by decide : ¬ 663430730 < 573049), state129, branch129]
  have state131 : q131 663430730 = 18601165241592745 := by
    simp only [q131, if_neg (by decide : ¬ 663430730 < 579121), state130, branch130]
  have state132 : q132 663430730 = 18579064733148767 := by
    simp only [q132, if_neg (by decide : ¬ 663430730 < 591361), state131, branch131]
  have state133 : q133 663430730 = 18557113417126011 := by
    simp only [q133, if_neg (by decide : ¬ 663430730 < 597529), state132, branch132]
  have state134 : q134 663430730 = 18535570663945711 := by
    simp only [q134, if_neg (by decide : ¬ 663430730 < 619369), state133, branch133]
  have state135 : q135 663430730 = 18514314787446481 := by
    simp only [q135, if_neg (by decide : ¬ 663430730 < 635209), state134, branch134]
  have state136 : q136 663430730 = 18493402452862637 := by
    simp only [q136, if_neg (by decide : ¬ 663430730 < 654481), state135, branch135]
  have state137 : q137 663430730 = 18472556478768049 := by
    simp only [q137, if_neg (by decide : ¬ 663430730 < 657721), state136, branch136]
  have state138 : q138 663430730 = 18451974232708935 := by
    simp only [q138, if_neg (by decide : ¬ 663430730 < 674041), state137, branch137]
  have state139 : q139 663430730 = 18431445355855150 := by
    simp only [q139, if_neg (by decide : ¬ 663430730 < 677329), state138, branch138]
  have state140 : q140 663430730 = 18411028955270999 := by
    simp only [q140, if_neg (by decide : ¬ 663430730 < 683929), state139, branch139]
  have state141 : q141 663430730 = 18390675723180220 := by
    simp only [q141, if_neg (by decide : ¬ 663430730 < 687241), state140, branch140]
  have state142 : q142 663430730 = 18370568027604515 := by
    simp only [q142, if_neg (by decide : ¬ 663430730 < 703921), state141, branch141]
  have state143 : q143 663430730 = 18350788574690354 := by
    simp only [q143, if_neg (by decide : ¬ 663430730 < 727609), state142, branch142]
  have state144 : q144 663430730 = 18331096355373147 := by
    simp only [q144, if_neg (by decide : ¬ 663430730 < 734449), state143, branch143]
  have state145 : q145 663430730 = 18311453673903795 := by
    simp only [q145, if_neg (by decide : ¬ 663430730 < 737881), state144, branch144]
  have state146 : q146 663430730 = 18291900958095509 := by
    simp only [q146, if_neg (by decide : ¬ 663430730 < 744769), state145, branch145]
  have state147 : q147 663430730 = 18272649050686610 := by
    simp only [q147, if_neg (by decide : ¬ 663430730 < 769129), state146, branch146]
  have state148 : q148 663430730 = 18253476899174206 := by
    simp only [q148, if_neg (by decide : ¬ 663430730 < 776161), state147, branch147]
  have state149 : q149 663430730 = 18234348232172152 := by
    simp only [q149, if_neg (by decide : ¬ 663430730 < 779689), state148, branch148]
  have state150 : q150 663430730 = 18215300480861577 := by
    simp only [q150, if_neg (by decide : ¬ 663430730 < 786769), state149, branch149]
  have state151 : q151 663430730 = 18196625501846239 := by
    simp only [q151, if_neg (by decide : ¬ 663430730 < 822649), state150, branch150]
  have state152 : q152 663430730 = 18178027068206445 := by
    simp only [q152, if_neg (by decide : ¬ 663430730 < 829921), state151, branch151]
  have state153 : q153 663430730 = 18159581130100728 := by
    simp only [q153, if_neg (by decide : ¬ 663430730 < 844561), state152, branch152]
  have state154 : q154 663430730 = 18141312042978780 := by
    simp only [q154, if_neg (by decide : ¬ 663430730 < 863041), state153, branch153]
  have state155 : q155 663430730 = 18123188113765175 := by
    simp only [q155, if_neg (by decide : ¬ 663430730 < 877969), state154, branch154]
  have state156 : q156 663430730 = 18105137081855913 := by
    simp only [q156, if_neg (by decide : ¬ 663430730 < 885481), state155, branch155]
  have state157 : q157 663430730 = 18087201916244433 := by
    simp only [q157, if_neg (by decide : ¬ 663430730 < 896809), state156, branch156]
  have state158 : q158 663430730 = 18069363413895492 := by
    simp only [q158, if_neg (by decide : ¬ 663430730 < 908209), state157, branch157]
  have state159 : q159 663430730 = 18051766101661063 := by
    simp only [q159, if_neg (by decide : ¬ 663430730 < 935089), state158, branch158]
  have state160 : q160 663430730 = 18034241586953772 := by
    simp only [q160, if_neg (by decide : ¬ 663430730 < 942841), state159, branch159]
  have state161 : q161 663430730 = 18016817046283481 := by
    simp only [q161, if_neg (by decide : ¬ 663430730 < 954529), state160, branch160]
  have state162 : q162 663430730 = 17999487141530028 := by
    simp only [q162, if_neg (by decide : ¬ 663430730 < 966289), state161, branch161]
  have state163 : q163 663430730 = 17982289983519505 := by
    simp only [q163, if_neg (by decide : ¬ 663430730 < 982081), state162, branch162]
  have state164 : q164 663430730 = 17965179688585330 := by
    simp only [q164, if_neg (by decide : ¬ 663430730 < 994009), state163, branch163]
  have state165 : q165 663430730 = 17948264608895473 := by
    simp only [q165, if_neg (by decide : ¬ 663430730 < 1018081), state164, branch164]
  have state166 : q166 663430730 = 17931408110268118 := by
    simp only [q166, if_neg (by decide : ¬ 663430730 < 1026169), state165, branch165]
  have state167 : q167 663430730 = 17914648731371662 := by
    simp only [q167, if_neg (by decide : ¬ 663430730 < 1038361), state166, branch166]
  have state168 : q168 663430730 = 17897912240861609 := by
    simp only [q168, if_neg (by decide : ¬ 663430730 < 1042441), state167, branch167]
  have state169 : q169 663430730 = 17881337832656924 := by
    simp only [q169, if_neg (by decide : ¬ 663430730 < 1062961), state168, branch168]
  have state170 : q170 663430730 = 17864785729827006 := by
    simp only [q170, if_neg (by decide : ¬ 663430730 < 1067089), state169, branch169]
  have state171 : q171 663430730 = 17848313826624448 := by
    simp only [q171, if_neg (by decide : ¬ 663430730 < 1079521), state170, branch170]
  have state172 : q172 663430730 = 17831984020705896 := by
    simp only [q172, if_neg (by decide : ¬ 663430730 < 1100401), state171, branch171]
  have state173 : q173 663430730 = 17815690816118199 := by
    simp only [q173, if_neg (by decide : ¬ 663430730 < 1104601), state172, branch172]
  have state174 : q174 663430730 = 17799519229570464 := by
    simp only [q174, if_neg (by decide : ¬ 663430730 < 1125721), state173, branch173]
  have state175 : q175 663430730 = 17783378252528478 := by
    simp only [q175, if_neg (by decide : ¬ 663430730 < 1129969), state174, branch174]
  have state176 : q176 663430730 = 17767317155843918 := by
    simp only [q176, if_neg (by decide : ¬ 663430730 < 1142761), state175, branch175]
  have state177 : q177 663430730 = 17751506774343084 := by
    simp only [q177, if_neg (by decide : ¬ 663430730 < 1181569), state176, branch176]
  have state178 : q178 663430730 = 17735752527180731 := by
    simp only [q178, if_neg (by decide : ¬ 663430730 < 1190281), state177, branch177]
  have state179 : q179 663430730 = 17720025176391545 := by
    simp only [q179, if_neg (by decide : ¬ 663430730 < 1194649), state178, branch178]
  have state180 : q180 663430730 = 17704349268936644 := by
    simp only [q180, if_neg (by decide : ¬ 663430730 < 1203409), state179, branch179]
  have state181 : q181 663430730 = 17688752606989182 := by
    simp only [q181, if_neg (by decide : ¬ 663430730 < 1216609), state180, branch180]
  have partition := sifted_eq 663430730 1096
  have levels : RoughRecursion.descending 1096 = l181 :=
    FourthRough.levels_eq.symm
  rw [levels] at partition
  exact partition.symm.trans ((sound181 663430730).symm.trans state181)

private def mask : ℕ := 0x3ff7dfdfffdfff7fdfff7df7fdfff77dffdffdf5ffdf75fffdffffddfff7ffffffffffff5f7ddf7f7fff7ff5ffff7fffdf7fdfdf77fffdffd75fffffffffdfdf77dfdff7ffffffdf7ff5f7fdf7ffff7ddf7ffdff7ffdfffdffffdd7fffdfffffdff5f77ffdff7ffff75ff7fffdffdffff7f77dffffdffdff7dffdfff77ffdfffdfffffdffdf7f7df7ff7ffffff7f7ff7fffdfffff7ffff77ffdf7fdfdff7fffdfddffffff77fffd7df7fff7ff7d7ff7ffffdfdffdffffffffdfffffff77f7fdf7ffff7dfffd7fdffff7ffddffdfdd77df7f7df7fdffdf7ffdf77ff7dfdffddf7ffdffffffdffdf5ff7df7f7ddffdfffffd77f7dffdffdfffdf7dfdf75fffff7ffffffd7fdf5f7ffffffdd77ffdf77dffdfff75dfdff5f7ffffdffdfffffdfff7ff7fff7ffdffff7ffffff5ffdffff7df7dff7ffdd7ff7fdffff7fffff7fffdf5dfdfffdf7f7fff7ff7ffdffff7ff7dff7f75dffd7fd7ddf7f7fdffffdff5ffff7dfffdfff7dfffffdf7fd7dffffffffdf77ffff77dfdffff7fd7ff7ddfdff5f7ff7fdffff7f75fffd7dfffffffffd77fffdf5ff7ffff7fdffff5ffdfffdf7dfdfffffdffdf7fdffd7fffdf7ffffffff77ff7f75d7ff7ff7fffdffffffffddffff7ff5df7ffddf7ff5fffd7ff7df77ff7ff5f77ffdff7df7ffdfffdffff7dfdffff7fffdffdff7f77f7fd7fffddfff77ff7ffdf7fdf7ff5ff7ffdffdffff7fdffdffd7ffffffdd7fd7fd7fdfdf75ffffffdf5dfff77d77dfff7fffffffdfff7ff7ddf7f75fffffff7dffff75dfffffff7dfdfffff7ffff7dff7fffd77f7fdf7dfdf77fffdfff7dffdfffff7d7ffffff7f75d7fdffff5ffff77ff7f7fdfdffff75ff7f7dfffdfdfffffffffd7fffdfffd7ff7dd77ff7ff5ff7ffdffdffff7ffffd7ff7fff7ff7dfffffff7ff5f7fdffdffd7fffff75ffffffff5ff7ffff77f7ddffffdff5df7dfdf77fffffdff7fffdfdffdfffd7ff7fffdffff7ddffdffd77ffdf7ddf7dffdffff7f7ff77fffdf5ff7ffdd7ff7dff5ffdffdff7f7dfffff5fffff7dfdff5fffff7dffdfdfffdfff77d7ff7ff7fdfdff5ff7dffffdffffffffffffdf7dfff7df7ff7dff5ff7fffff7dffdf7df5f7dff7dfdd75dfff7ff77d7dfffffffffdfff7fdfdffdfffdf7f7fdffdf7ff7d77fffff5ffff7dfffd7fffdffffffff7d7ddffff7ffdf7fffddfdfffff7dfff7ff7ffffff5d7ff7ffffffdff7ffff7ffffffff7ddf7ffdfffdfdf7ff7ff7dffdff7ff7f7fdfffffdffffdfffffdf77ffffffdffd7fff5dfff7fdffdffffddf7f77df7ffdffddffff7f77ffdffdffdfffd77dffd7fffdffdd7fffddf7df7ff7f7fdffdffffdf7fd77d7ffffdfdffdfffd7fd75ffffffdfffffd7ddf7ff5ffff7fdf5ff5f7ff7fdffff7ff7ff5ff7ffff7fff5f7ffffdffd7fdfdfffdf7fffff5ffdff5fffffff77ffdff5fffd7ddffff7ff7ffff7fdffdf5f7df77fffdf7ff7ff5fffdfdd77dffff7f7fdfdf7ddffff7d7fffffffdffff7f7ffffd77ff5f7fff7f7ffffdfff7dff7f7dfffdfffffdf7dfdd7dff7fffdf7d7fff7ffff7df77dffff5ffdf77f7ffffff7ff5f7ff7fffff7fffff77ff7dffdffffff77d7fffdffddf5fffd7ff7ff77ffffffdf7dfdf7fffdff7fffffdf7ddfffffd77ffdf7ddf7ffffffdffdf5ffdff7dfff7fffdffffffdf7ffddffff5f7dfffffdd77fffffffffd7ff7fff7f7df77ffdd75dfffffdffffff7dff7fffd7ff7ffffdfff77df7dffd7ddffff7ffffffff7dfdf7df77ffdf7dffdff5d77ffffffffff77f77dffd75ffdff7ff7dffff5ffdff7f7fdfff7fff7ffddffffdf7dff7f77ff7ffdffdff7f7ddffd7fdffff5ff7df7f7fd7fdf5f77fffdfdf7fdffff7df7ffdffdffdff5f7fdfff7dff7f7ddffdfdfffff7ffddfffffff7ffdffdf77f7fdf7fffffdf77f7fd7fff7f7ff77dfdfffdfff77f77f7df7ddf7f7ddfff7fff7ffdffddfff7dd7dffffffd7ffffff5df5f7ddfff7fff7ffdff7fffdffd7fdf7f77f77dffd7fffdfffff7dfff75ffff7fdffdfffffff5f7ffffdfff7fdffffddfff7ddf7ffffffff7ffff75ff7ffdf7fffddffff5ff5fffffff77ffffffd7fdfdf75ffff75dfff7fffdff5fffff7f7fdfdffff75f7ffffdf5ff5ffdd77d7fdffffdfffdf7f7dfffdf7ffdff7ffdfffdfff7fdfff7ff7fdfdf7df7fdffffddf7ff5fffdfff7ffffff5f77ffddffdf7fffff7f7fdfdffdff5fffffff77df7f77f77ffff7dffdf77dfffffff7ffdf7ddfffffd75ffff77df7f7dffdffff75f77f7ddffffffffdffdffdf5ffdff7f7fdffff7dfff77fffdfdff7dfdffff7ff7df7ddffff7d7fdffdf7dfdfffdf7d7ff7fdf7f7df77f7dfffdf7ffddffdfddfdff7ff5dffffff77ffdf7ffffdffdfddfdf7fd7fd7ff7fff7f7dffffffff5dfdf7fffff7dd7ddfffffd7ffffdf5dffffff77ffff7dff5ff7dffd7df77ffdf7dff7ffff77fffff7d77dfdf7dffdf75ffffffff7ff7ff5fffd7fdfddffffdfffffdffddffffddf7f7ffffff5fffff7f7fff7df5f7ff77ffff77dfff7ff7ff7dff7ffdfffd7ffffdfddf7ff7ff7f7dffddf7f77fffffdfffdffffdd7fd7fdffff7ff5dffffdf77ff5ff5ff7ffff7fffff7fdf7f7dfffdfdff5ffffffdf7ff5f7fff7d7df7fdf7fffffff7fdfdff7fffdfff7ddf7ff5ffff77ffff77df7ff7f77ffdf7ddfdfffff7f7ffffff5fffdffd7ff7fdfff75dffffdd7ffffff7f7ffffdffdfff7dd7fdfdff5ffdfffd77f7df77ffff7ff7fffdffddfdf77f7fd7dfffff7f77d7ff7fd7dfffff5ffffffd7fffffffdf7fffdfdff5f7fff7dfff77ff7ff5f7ff7ddffdf7f7ff77dffd7fffdf77dffd7ffffdfdff5fffdffdf7ff5f77dffdfff7ffffffff77f7dffdff7ffdf7ff7df75fffff5d7fd7dff7df7ffdf7ffffdf5dfff77f7fffdff5dffffdfffd7ff7dffdf77ff7dfdffddf7ffddf7fffdf7ff7fffff7f7fdf5ffdfffd77d7ffffff5f7ff7fdfddf7ffffffdf7ffff75ffdff5f7fd7ff77ffff77fffdfdf7ddf7ff7df7f7ddfddfdf7fff7dffd77ffdff5fffdfdff7ffff75ff7dfdffdffffffff7dfff77ff5f77ffffffd7fdfdf7fdfffffdffdf7ffdd77ffddf7ffff7dd7fd7fdffff7ff7f77dfff7fffff7df7fdfdd7dffdff7dfff7ffffdf5fffdfffffff7ff5ffddf7f7ff7dffff75df7ffdffdffdf7dfffffddfffffff5dffdfff77dfff77f77dfddffffdf77fffdfff77ff5f7ddffd7fd7ddfdf7dff7f7fd7ddffff5f7fffdfffdf7fffdfffffdffff5fffd7fdffd7fdfff7ffffffdf77dfdff7d77ffdf7fdffff7f7ffffd7dffdf7fffff7fdffdfff77ff7f7dffddf7f7df77d7fd7ffffffdf77f7fff7ff5f7dfffdfdd77ffff7fd7fd7fff5fffffddfff7fdf5ff5ff7dffd7dfffdffff7ff7f7fffddf5f7fd77fffdfdfffffff7fdfddffff5fffff7dfffffdfdff7df7d7dff7dfdf7df7fd7ff7fdf5f7dff7fffdfddf7f75fffffdff7ff7f7fd7fdfdffdff5ff7df7ffdf77dfdffff77ffff7dffffffdfff7ff77ffff7dfffd7fd7ddf5f77ff7dfdf7dff7f77ffffffdf5dffffdf7fdfddf7ffdff5d77d7fff7fffffff7fdfddf7dffffff77d7ff75ffff75f7ffffdf5df7ff5df7f7df7dfffffff77ffdff7ffdf7dfffd7dffdfffffdd77fffdffdfdff7f77ffdf7ffffff7df7d7ff7ddffff7f7ff7fff5ff5f77df7ffdd7fdf7f7dd7ff7fdf7ffdffdf7fdfffffff7ffddffd7dd77fffff7f7fffddf5ffff7ff7ff7dff7df5f75fffdffff7df7f7fff7dffd7fffff75df7ffdff5ffff7df77dffff5ffdffdf7fffdff7dfdff5ff7ffffffdfdf7fd7fd7dff5ff5ff5f7fdfffffdffff5dfff7dd7fff7ff7d7ff7dfffdf5fffff7d7df75ffdfffff7ffff77ff5f75f77fffdfddfff7fd77ffdff5ffff7ddfff7fd7dfffff7df7f7fdfddf7ffdd7ff7fff7df7f7ddf7ffdff5ff7ff5ff7d7dd7fdf7ff7f7ffffd75dfdfffdffffdf7fff5fffd7fd7ff77ff5f77df7d7ffffff7ff5d7ffffdfddfdf7ff77dffd77fffffdfffd7fdffffdf77ff7dffdfddfff77f7fd7ffffff5f7ddfff7ff7fdfdf7dff7f7fffddf7f7ddfff7fff5df5ffdff7ffddfdff5ff7d77f7dd77df7f75ff7ffdffddfdfffd7ff7ffffdf5f77f7fdffff7fffffddf7f7ff7ddfff7df7ff7ddf5df7ffdf77d7dfffff5ffddf7dfdd7fff7f75fffdfdf77fffff7fffdfdff5df5fffd7ff7fd75ffdf7fdfff7fd7fdf7f75df7f7dfffff5fffd7fffdf7dffdff5d77dfff7fff7f7ff7fdffd77dffff7df7dfdff5ffdff5dfffffd77dffffdff7d7dd7ddfff77f77f7ddf7ff7f7ff7ff7dd75ff7ff7d77f7dd77ffdff7fffdfdf7dffffffff7d7ff75df5f75ffff7fdffdf5f7ddffdfdf7dff7f7fd7ffffdf7dfdf

private theorem mask_ok :
    mask = lowBits (FourthSmallBand001.mask >>> 0) 24654 := by fourth_kernel_rfl

private theorem bit_ok {p : ℕ} (lower : 1103 < p) (upper : p ≤ 25757) :
    mask.testBit (p - 1104) = false ↔ p.Prime := by
  rw [mask_ok]
  have checked := mask_segment_prime_iff (a := 1103) (offset := 0) (k := 24654)
    (rows_ok 262144) (by decide) (by decide) (by decide) FourthSmallBand001.mask_ok (by decide)
    (show p - 1104 < 24654 by omega)
  simpa only [show 1103 + 0 + 1 + (p - 1104) = p by omega] using checked

private def computed (left right : ℕ) :=
  evalSlice 663430730 1103 mask FifthRough.read left right

private theorem add_slices {a b c l r total : ℕ} (ab : a ≤ b) (bc : b ≤ c)
    (left : computed a b = l) (right : computed b c = r) (sum : l + r = total) :
    computed a c = total :=
  (slice_join ab bc).trans ((congrArg₂ (· + ·) left right).trans sum)

private theorem computed_sound : computed 1104 25758 = semiprimeSum 663430730 1103 := by
  have root : (663430730 : ℕ).sqrt = 25757 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  apply evalSemiprimes_sound (show 25758 = (663430730 : ℕ).sqrt + 1 by rw [root])
  · intro p hp hs
    exact bit_ok hp (by omega)
  · intro p _ _
    exact FifthRough.read_correct (p - 1)
  · intro p _ _
    exact FifthRough.read_correct (663430730 / p)

private theorem slice1104 : computed 1104 1360 = 452749763667644 := by fourth_kernel_rfl
private theorem slice1360 : computed 1360 1616 = 448963685934951 := by fourth_kernel_rfl
private theorem slice1616 : computed 1616 1872 = 317891005043849 := by fourth_kernel_rfl
private theorem slice1872 : computed 1872 2128 = 298424584725820 := by fourth_kernel_rfl
private theorem slice2128 : computed 2128 2384 = 281971043745230 := by fourth_kernel_rfl
private theorem slice2384 : computed 2384 2640 = 205408647822748 := by fourth_kernel_rfl
private theorem slice2640 : computed 2640 2896 = 242046732787320 := by fourth_kernel_rfl
private theorem slice2896 : computed 2896 3152 = 173453050203753 := by fourth_kernel_rfl
private theorem slice3152 : computed 3152 3408 = 188944898672511 := by fourth_kernel_rfl
private theorem slice3408 : computed 3408 3664 = 170863643620186 := by fourth_kernel_rfl
private theorem slice3664 : computed 3664 3920 = 160196217350562 := by fourth_kernel_rfl
private theorem slice3920 : computed 3920 4176 = 141661710039746 := by fourth_kernel_rfl
private theorem slice4176 : computed 4176 4432 = 129810020447438 := by fourth_kernel_rfl
private theorem slice4432 : computed 4432 4688 = 131236577937885 := by fourth_kernel_rfl
private theorem slice4688 : computed 4688 4944 = 112690361207833 := by fourth_kernel_rfl
private theorem slice4944 : computed 4944 5200 = 119180025233392 := by fourth_kernel_rfl
private theorem slice5200 : computed 5200 5456 = 106142160284631 := by fourth_kernel_rfl
private theorem slice5456 : computed 5456 5712 = 108680766771265 := by fourth_kernel_rfl
private theorem slice5712 : computed 5712 5968 = 97720880964677 := by fourth_kernel_rfl
private theorem slice5968 : computed 5968 6224 = 93781760307879 := by fourth_kernel_rfl
private theorem slice6224 : computed 6224 6480 = 93676826170731 := by fourth_kernel_rfl
private theorem slice6480 : computed 6480 6736 = 84107032742890 := by fourth_kernel_rfl
private theorem slice6736 : computed 6736 6992 = 89968844210057 := by fourth_kernel_rfl
private theorem slice6992 : computed 6992 7248 = 78413776869471 := by fourth_kernel_rfl
private theorem slice7248 : computed 7248 7504 = 62187324204398 := by fourth_kernel_rfl
private theorem slice7504 : computed 7504 7760 = 91889003364377 := by fourth_kernel_rfl
private theorem slice7760 : computed 7760 8016 = 61047792576190 := by fourth_kernel_rfl
private theorem slice8016 : computed 8016 8272 = 69115756875861 := by fourth_kernel_rfl
private theorem slice8272 : computed 8272 8528 = 62313780391550 := by fourth_kernel_rfl
private theorem slice8528 : computed 8528 8784 = 74387507397673 := by fourth_kernel_rfl
private theorem slice8784 : computed 8784 9040 = 61054515601908 := by fourth_kernel_rfl
private theorem slice9040 : computed 9040 9296 = 63790566012312 := by fourth_kernel_rfl
private theorem slice9296 : computed 9296 9552 = 68285676774707 := by fourth_kernel_rfl
private theorem slice9552 : computed 9552 9808 = 54089426286572 := by fourth_kernel_rfl
private theorem slice9808 : computed 9808 10064 = 50818503273757 := by fourth_kernel_rfl
private theorem slice10064 : computed 10064 10320 = 61324270589369 := by fourth_kernel_rfl
private theorem slice10320 : computed 10320 10576 = 48270606299306 := by fourth_kernel_rfl
private theorem slice10576 : computed 10576 10832 = 49006407517924 := by fourth_kernel_rfl
private theorem slice10832 : computed 10832 11088 = 51538450806362 := by fourth_kernel_rfl
private theorem slice11088 : computed 11088 11344 = 46714073160293 := by fourth_kernel_rfl
private theorem slice11344 : computed 11344 11600 = 45563608013539 := by fourth_kernel_rfl
private theorem slice11600 : computed 11600 11856 = 42597884893604 := by fourth_kernel_rfl
private theorem slice11856 : computed 11856 12112 = 48231222823579 := by fourth_kernel_rfl
private theorem slice12112 : computed 12112 12368 = 40637735050562 := by fourth_kernel_rfl
private theorem slice12368 : computed 12368 12624 = 52335607736373 := by fourth_kernel_rfl
private theorem slice12624 : computed 12624 12880 = 37220880337126 := by fourth_kernel_rfl
private theorem slice12880 : computed 12880 13136 = 45357797640667 := by fourth_kernel_rfl
private theorem slice13136 : computed 13136 13392 = 36961629259491 := by fourth_kernel_rfl
private theorem slice13392 : computed 13392 13648 = 36031073940901 := by fourth_kernel_rfl
private theorem slice13648 : computed 13648 13904 = 43560790808125 := by fourth_kernel_rfl
private theorem slice13904 : computed 13904 14160 = 32898297322250 := by fourth_kernel_rfl
private theorem slice14160 : computed 14160 14416 = 29446969222844 := by fourth_kernel_rfl
private theorem slice14416 : computed 14416 14672 = 37990815712201 := by fourth_kernel_rfl
private theorem slice14672 : computed 14672 14928 = 37123076200636 := by fourth_kernel_rfl
private theorem slice14928 : computed 14928 15184 = 31196483796650 := by fourth_kernel_rfl
private theorem slice15184 : computed 15184 15440 = 37790466219894 := by fourth_kernel_rfl
private theorem slice15440 : computed 15440 15696 = 33258898618707 := by fourth_kernel_rfl
private theorem slice15696 : computed 15696 15952 = 31144070366378 := by fourth_kernel_rfl
private theorem slice15952 : computed 15952 16208 = 28029248011252 := by fourth_kernel_rfl
private theorem slice16208 : computed 16208 16464 = 27268299469167 := by fourth_kernel_rfl
private theorem slice16464 : computed 16464 16720 = 26608877038336 := by fourth_kernel_rfl
private theorem slice16720 : computed 16720 16976 = 23829118034140 := by fourth_kernel_rfl
private theorem slice16976 : computed 16976 17232 = 28179057894022 := by fourth_kernel_rfl
private theorem slice17232 : computed 17232 17488 = 26372709597936 := by fourth_kernel_rfl
private theorem slice17488 : computed 17488 17744 = 23822255764614 := by fourth_kernel_rfl
private theorem slice17744 : computed 17744 18000 = 25821325723622 := by fourth_kernel_rfl
private theorem slice18000 : computed 18000 18256 = 24926373342867 := by fourth_kernel_rfl
private theorem slice18256 : computed 18256 18512 = 23283955568349 := by fourth_kernel_rfl
private theorem slice18512 : computed 18512 18768 = 18384706706455 := by fourth_kernel_rfl
private theorem slice18768 : computed 18768 19024 = 16204279691145 := by fourth_kernel_rfl
private theorem slice19024 : computed 19024 19280 = 19591378980294 := by fourth_kernel_rfl
private theorem slice19280 : computed 19280 19536 = 21833857927051 := by fourth_kernel_rfl
private theorem slice19536 : computed 19536 19792 = 17439598634231 := by fourth_kernel_rfl
private theorem slice19792 : computed 19792 20048 = 19454018413261 := by fourth_kernel_rfl
private theorem slice20048 : computed 20048 20304 = 17305262820148 := by fourth_kernel_rfl
private theorem slice20304 : computed 20304 20560 = 17149298617752 := by fourth_kernel_rfl
private theorem slice20560 : computed 20560 20816 = 14445629000723 := by fourth_kernel_rfl
private theorem slice20816 : computed 20816 21072 = 14977068179743 := by fourth_kernel_rfl
private theorem slice21072 : computed 21072 21328 = 13723860072203 := by fourth_kernel_rfl
private theorem slice21328 : computed 21328 21584 = 13963485717649 := by fourth_kernel_rfl
private theorem slice21584 : computed 21584 21840 = 13198198366014 := by fourth_kernel_rfl
private theorem slice21840 : computed 21840 22096 = 12834757687800 := by fourth_kernel_rfl
private theorem slice22096 : computed 22096 22352 = 10760974987943 := by fourth_kernel_rfl
private theorem slice22352 : computed 22352 22608 = 8896901297694 := by fourth_kernel_rfl
private theorem slice22608 : computed 22608 22864 = 10850261248532 := by fourth_kernel_rfl
private theorem slice22864 : computed 22864 23120 = 9573194069878 := by fourth_kernel_rfl
private theorem slice23120 : computed 23120 23376 = 7688195282631 := by fourth_kernel_rfl
private theorem slice23376 : computed 23376 23632 = 6640781697667 := by fourth_kernel_rfl
private theorem slice23632 : computed 23632 23888 = 6680404902942 := by fourth_kernel_rfl
private theorem slice23888 : computed 23888 24144 = 6566350859446 := by fourth_kernel_rfl
private theorem slice24144 : computed 24144 24400 = 3663494229961 := by fourth_kernel_rfl
private theorem slice24400 : computed 24400 24656 = 3315359832943 := by fourth_kernel_rfl
private theorem slice24656 : computed 24656 24912 = 2892433814508 := by fourth_kernel_rfl
private theorem slice24912 : computed 24912 25168 = 2335246386173 := by fourth_kernel_rfl
private theorem slice25168 : computed 25168 25424 = 1563914024371 := by fourth_kernel_rfl
private theorem slice25424 : computed 25424 25680 = 660282055788 := by fourth_kernel_rfl
private theorem slice25680 : computed 25680 25758 = 30464196942 := by fourth_kernel_rfl

private theorem semiprimes : semiprimeSum 663430730 1103 = 6573929866004748 := by
  apply computed_sound.symm.trans
  have sum0 := slice1104
  have sum1 : computed 1104 1616 = 901713449602595 :=
    add_slices (b := 1360) (by decide) (by decide) sum0 slice1360 (by decide)
  have sum2 : computed 1104 1872 = 1219604454646444 :=
    add_slices (b := 1616) (by decide) (by decide) sum1 slice1616 (by decide)
  have sum3 : computed 1104 2128 = 1518029039372264 :=
    add_slices (b := 1872) (by decide) (by decide) sum2 slice1872 (by decide)
  have sum4 : computed 1104 2384 = 1800000083117494 :=
    add_slices (b := 2128) (by decide) (by decide) sum3 slice2128 (by decide)
  have sum5 : computed 1104 2640 = 2005408730940242 :=
    add_slices (b := 2384) (by decide) (by decide) sum4 slice2384 (by decide)
  have sum6 : computed 1104 2896 = 2247455463727562 :=
    add_slices (b := 2640) (by decide) (by decide) sum5 slice2640 (by decide)
  have sum7 : computed 1104 3152 = 2420908513931315 :=
    add_slices (b := 2896) (by decide) (by decide) sum6 slice2896 (by decide)
  have sum8 : computed 1104 3408 = 2609853412603826 :=
    add_slices (b := 3152) (by decide) (by decide) sum7 slice3152 (by decide)
  have sum9 : computed 1104 3664 = 2780717056224012 :=
    add_slices (b := 3408) (by decide) (by decide) sum8 slice3408 (by decide)
  have sum10 : computed 1104 3920 = 2940913273574574 :=
    add_slices (b := 3664) (by decide) (by decide) sum9 slice3664 (by decide)
  have sum11 : computed 1104 4176 = 3082574983614320 :=
    add_slices (b := 3920) (by decide) (by decide) sum10 slice3920 (by decide)
  have sum12 : computed 1104 4432 = 3212385004061758 :=
    add_slices (b := 4176) (by decide) (by decide) sum11 slice4176 (by decide)
  have sum13 : computed 1104 4688 = 3343621581999643 :=
    add_slices (b := 4432) (by decide) (by decide) sum12 slice4432 (by decide)
  have sum14 : computed 1104 4944 = 3456311943207476 :=
    add_slices (b := 4688) (by decide) (by decide) sum13 slice4688 (by decide)
  have sum15 : computed 1104 5200 = 3575491968440868 :=
    add_slices (b := 4944) (by decide) (by decide) sum14 slice4944 (by decide)
  have sum16 : computed 1104 5456 = 3681634128725499 :=
    add_slices (b := 5200) (by decide) (by decide) sum15 slice5200 (by decide)
  have sum17 : computed 1104 5712 = 3790314895496764 :=
    add_slices (b := 5456) (by decide) (by decide) sum16 slice5456 (by decide)
  have sum18 : computed 1104 5968 = 3888035776461441 :=
    add_slices (b := 5712) (by decide) (by decide) sum17 slice5712 (by decide)
  have sum19 : computed 1104 6224 = 3981817536769320 :=
    add_slices (b := 5968) (by decide) (by decide) sum18 slice5968 (by decide)
  have sum20 : computed 1104 6480 = 4075494362940051 :=
    add_slices (b := 6224) (by decide) (by decide) sum19 slice6224 (by decide)
  have sum21 : computed 1104 6736 = 4159601395682941 :=
    add_slices (b := 6480) (by decide) (by decide) sum20 slice6480 (by decide)
  have sum22 : computed 1104 6992 = 4249570239892998 :=
    add_slices (b := 6736) (by decide) (by decide) sum21 slice6736 (by decide)
  have sum23 : computed 1104 7248 = 4327984016762469 :=
    add_slices (b := 6992) (by decide) (by decide) sum22 slice6992 (by decide)
  have sum24 : computed 1104 7504 = 4390171340966867 :=
    add_slices (b := 7248) (by decide) (by decide) sum23 slice7248 (by decide)
  have sum25 : computed 1104 7760 = 4482060344331244 :=
    add_slices (b := 7504) (by decide) (by decide) sum24 slice7504 (by decide)
  have sum26 : computed 1104 8016 = 4543108136907434 :=
    add_slices (b := 7760) (by decide) (by decide) sum25 slice7760 (by decide)
  have sum27 : computed 1104 8272 = 4612223893783295 :=
    add_slices (b := 8016) (by decide) (by decide) sum26 slice8016 (by decide)
  have sum28 : computed 1104 8528 = 4674537674174845 :=
    add_slices (b := 8272) (by decide) (by decide) sum27 slice8272 (by decide)
  have sum29 : computed 1104 8784 = 4748925181572518 :=
    add_slices (b := 8528) (by decide) (by decide) sum28 slice8528 (by decide)
  have sum30 : computed 1104 9040 = 4809979697174426 :=
    add_slices (b := 8784) (by decide) (by decide) sum29 slice8784 (by decide)
  have sum31 : computed 1104 9296 = 4873770263186738 :=
    add_slices (b := 9040) (by decide) (by decide) sum30 slice9040 (by decide)
  have sum32 : computed 1104 9552 = 4942055939961445 :=
    add_slices (b := 9296) (by decide) (by decide) sum31 slice9296 (by decide)
  have sum33 : computed 1104 9808 = 4996145366248017 :=
    add_slices (b := 9552) (by decide) (by decide) sum32 slice9552 (by decide)
  have sum34 : computed 1104 10064 = 5046963869521774 :=
    add_slices (b := 9808) (by decide) (by decide) sum33 slice9808 (by decide)
  have sum35 : computed 1104 10320 = 5108288140111143 :=
    add_slices (b := 10064) (by decide) (by decide) sum34 slice10064 (by decide)
  have sum36 : computed 1104 10576 = 5156558746410449 :=
    add_slices (b := 10320) (by decide) (by decide) sum35 slice10320 (by decide)
  have sum37 : computed 1104 10832 = 5205565153928373 :=
    add_slices (b := 10576) (by decide) (by decide) sum36 slice10576 (by decide)
  have sum38 : computed 1104 11088 = 5257103604734735 :=
    add_slices (b := 10832) (by decide) (by decide) sum37 slice10832 (by decide)
  have sum39 : computed 1104 11344 = 5303817677895028 :=
    add_slices (b := 11088) (by decide) (by decide) sum38 slice11088 (by decide)
  have sum40 : computed 1104 11600 = 5349381285908567 :=
    add_slices (b := 11344) (by decide) (by decide) sum39 slice11344 (by decide)
  have sum41 : computed 1104 11856 = 5391979170802171 :=
    add_slices (b := 11600) (by decide) (by decide) sum40 slice11600 (by decide)
  have sum42 : computed 1104 12112 = 5440210393625750 :=
    add_slices (b := 11856) (by decide) (by decide) sum41 slice11856 (by decide)
  have sum43 : computed 1104 12368 = 5480848128676312 :=
    add_slices (b := 12112) (by decide) (by decide) sum42 slice12112 (by decide)
  have sum44 : computed 1104 12624 = 5533183736412685 :=
    add_slices (b := 12368) (by decide) (by decide) sum43 slice12368 (by decide)
  have sum45 : computed 1104 12880 = 5570404616749811 :=
    add_slices (b := 12624) (by decide) (by decide) sum44 slice12624 (by decide)
  have sum46 : computed 1104 13136 = 5615762414390478 :=
    add_slices (b := 12880) (by decide) (by decide) sum45 slice12880 (by decide)
  have sum47 : computed 1104 13392 = 5652724043649969 :=
    add_slices (b := 13136) (by decide) (by decide) sum46 slice13136 (by decide)
  have sum48 : computed 1104 13648 = 5688755117590870 :=
    add_slices (b := 13392) (by decide) (by decide) sum47 slice13392 (by decide)
  have sum49 : computed 1104 13904 = 5732315908398995 :=
    add_slices (b := 13648) (by decide) (by decide) sum48 slice13648 (by decide)
  have sum50 : computed 1104 14160 = 5765214205721245 :=
    add_slices (b := 13904) (by decide) (by decide) sum49 slice13904 (by decide)
  have sum51 : computed 1104 14416 = 5794661174944089 :=
    add_slices (b := 14160) (by decide) (by decide) sum50 slice14160 (by decide)
  have sum52 : computed 1104 14672 = 5832651990656290 :=
    add_slices (b := 14416) (by decide) (by decide) sum51 slice14416 (by decide)
  have sum53 : computed 1104 14928 = 5869775066856926 :=
    add_slices (b := 14672) (by decide) (by decide) sum52 slice14672 (by decide)
  have sum54 : computed 1104 15184 = 5900971550653576 :=
    add_slices (b := 14928) (by decide) (by decide) sum53 slice14928 (by decide)
  have sum55 : computed 1104 15440 = 5938762016873470 :=
    add_slices (b := 15184) (by decide) (by decide) sum54 slice15184 (by decide)
  have sum56 : computed 1104 15696 = 5972020915492177 :=
    add_slices (b := 15440) (by decide) (by decide) sum55 slice15440 (by decide)
  have sum57 : computed 1104 15952 = 6003164985858555 :=
    add_slices (b := 15696) (by decide) (by decide) sum56 slice15696 (by decide)
  have sum58 : computed 1104 16208 = 6031194233869807 :=
    add_slices (b := 15952) (by decide) (by decide) sum57 slice15952 (by decide)
  have sum59 : computed 1104 16464 = 6058462533338974 :=
    add_slices (b := 16208) (by decide) (by decide) sum58 slice16208 (by decide)
  have sum60 : computed 1104 16720 = 6085071410377310 :=
    add_slices (b := 16464) (by decide) (by decide) sum59 slice16464 (by decide)
  have sum61 : computed 1104 16976 = 6108900528411450 :=
    add_slices (b := 16720) (by decide) (by decide) sum60 slice16720 (by decide)
  have sum62 : computed 1104 17232 = 6137079586305472 :=
    add_slices (b := 16976) (by decide) (by decide) sum61 slice16976 (by decide)
  have sum63 : computed 1104 17488 = 6163452295903408 :=
    add_slices (b := 17232) (by decide) (by decide) sum62 slice17232 (by decide)
  have sum64 : computed 1104 17744 = 6187274551668022 :=
    add_slices (b := 17488) (by decide) (by decide) sum63 slice17488 (by decide)
  have sum65 : computed 1104 18000 = 6213095877391644 :=
    add_slices (b := 17744) (by decide) (by decide) sum64 slice17744 (by decide)
  have sum66 : computed 1104 18256 = 6238022250734511 :=
    add_slices (b := 18000) (by decide) (by decide) sum65 slice18000 (by decide)
  have sum67 : computed 1104 18512 = 6261306206302860 :=
    add_slices (b := 18256) (by decide) (by decide) sum66 slice18256 (by decide)
  have sum68 : computed 1104 18768 = 6279690913009315 :=
    add_slices (b := 18512) (by decide) (by decide) sum67 slice18512 (by decide)
  have sum69 : computed 1104 19024 = 6295895192700460 :=
    add_slices (b := 18768) (by decide) (by decide) sum68 slice18768 (by decide)
  have sum70 : computed 1104 19280 = 6315486571680754 :=
    add_slices (b := 19024) (by decide) (by decide) sum69 slice19024 (by decide)
  have sum71 : computed 1104 19536 = 6337320429607805 :=
    add_slices (b := 19280) (by decide) (by decide) sum70 slice19280 (by decide)
  have sum72 : computed 1104 19792 = 6354760028242036 :=
    add_slices (b := 19536) (by decide) (by decide) sum71 slice19536 (by decide)
  have sum73 : computed 1104 20048 = 6374214046655297 :=
    add_slices (b := 19792) (by decide) (by decide) sum72 slice19792 (by decide)
  have sum74 : computed 1104 20304 = 6391519309475445 :=
    add_slices (b := 20048) (by decide) (by decide) sum73 slice20048 (by decide)
  have sum75 : computed 1104 20560 = 6408668608093197 :=
    add_slices (b := 20304) (by decide) (by decide) sum74 slice20304 (by decide)
  have sum76 : computed 1104 20816 = 6423114237093920 :=
    add_slices (b := 20560) (by decide) (by decide) sum75 slice20560 (by decide)
  have sum77 : computed 1104 21072 = 6438091305273663 :=
    add_slices (b := 20816) (by decide) (by decide) sum76 slice20816 (by decide)
  have sum78 : computed 1104 21328 = 6451815165345866 :=
    add_slices (b := 21072) (by decide) (by decide) sum77 slice21072 (by decide)
  have sum79 : computed 1104 21584 = 6465778651063515 :=
    add_slices (b := 21328) (by decide) (by decide) sum78 slice21328 (by decide)
  have sum80 : computed 1104 21840 = 6478976849429529 :=
    add_slices (b := 21584) (by decide) (by decide) sum79 slice21584 (by decide)
  have sum81 : computed 1104 22096 = 6491811607117329 :=
    add_slices (b := 21840) (by decide) (by decide) sum80 slice21840 (by decide)
  have sum82 : computed 1104 22352 = 6502572582105272 :=
    add_slices (b := 22096) (by decide) (by decide) sum81 slice22096 (by decide)
  have sum83 : computed 1104 22608 = 6511469483402966 :=
    add_slices (b := 22352) (by decide) (by decide) sum82 slice22352 (by decide)
  have sum84 : computed 1104 22864 = 6522319744651498 :=
    add_slices (b := 22608) (by decide) (by decide) sum83 slice22608 (by decide)
  have sum85 : computed 1104 23120 = 6531892938721376 :=
    add_slices (b := 22864) (by decide) (by decide) sum84 slice22864 (by decide)
  have sum86 : computed 1104 23376 = 6539581134004007 :=
    add_slices (b := 23120) (by decide) (by decide) sum85 slice23120 (by decide)
  have sum87 : computed 1104 23632 = 6546221915701674 :=
    add_slices (b := 23376) (by decide) (by decide) sum86 slice23376 (by decide)
  have sum88 : computed 1104 23888 = 6552902320604616 :=
    add_slices (b := 23632) (by decide) (by decide) sum87 slice23632 (by decide)
  have sum89 : computed 1104 24144 = 6559468671464062 :=
    add_slices (b := 23888) (by decide) (by decide) sum88 slice23888 (by decide)
  have sum90 : computed 1104 24400 = 6563132165694023 :=
    add_slices (b := 24144) (by decide) (by decide) sum89 slice24144 (by decide)
  have sum91 : computed 1104 24656 = 6566447525526966 :=
    add_slices (b := 24400) (by decide) (by decide) sum90 slice24400 (by decide)
  have sum92 : computed 1104 24912 = 6569339959341474 :=
    add_slices (b := 24656) (by decide) (by decide) sum91 slice24656 (by decide)
  have sum93 : computed 1104 25168 = 6571675205727647 :=
    add_slices (b := 24912) (by decide) (by decide) sum92 slice24912 (by decide)
  have sum94 : computed 1104 25424 = 6573239119752018 :=
    add_slices (b := 25168) (by decide) (by decide) sum93 slice25168 (by decide)
  have sum95 : computed 1104 25680 = 6573899401807806 :=
    add_slices (b := 25424) (by decide) (by decide) sum94 slice25424 (by decide)
  have sum96 : computed 1104 25758 = 6573929866004748 :=
    add_slices (b := 25680) (by decide) (by decide) sum95 slice25680 (by decide)
  exact sum96

theorem prime_sum : primes (663430730 : ℤ) = 11114822740984434 := by
  have partition := FourthMeissel.meissel (v := 663430730) (r := 1103) (by decide)
  rw [sifted, semiprimes] at partition
  have exactSum : primePrefix 663430730 = 11114822740984434 := by omega
  exact (cast_primePrefix 663430730).symm.trans (by exact_mod_cast exactSum)

theorem not_prime : ¬ (663430730 : ℕ).Prime := by
  intro prime
  have even : 2 ∣ (663430730 : ℕ) := ⟨331715365, rfl⟩
  rcases (Nat.dvd_prime prime).mp even with impossible | impossible <;> omega

theorem lower_value : others (663430730 : ℤ) = 208955344344897381 := by
  have big := twice_total 663430730
  have part := Progress.partition (663430730 : ℤ)
  rw [prime_sum] at part
  norm_num at big
  omega

theorem lower_eq : others (663430730 : ℤ) = total (646460121 : ℤ) := by
  rw [lower_value]
  have small := twice_total 646460121
  norm_num at small
  omega

#print axioms prime_sum
#print axioms not_prime
#print axioms lower_value
#print axioms lower_eq

end OMA.S_mo_212985.LowerSixthEndpoint
