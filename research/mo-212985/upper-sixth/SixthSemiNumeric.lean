import SixthSemiprimeCore


set_option maxRecDepth 160000
set_option maxHeartbeats 0

namespace OMA.S_mo_212985.SixthSemiprime


private theorem computed1440 : computed 1440 1696 = 7376729255416829 := by fourth_kernel_rfl
private theorem computed1696 : computed 1696 1952 = 5852076164514273 := by fourth_kernel_rfl
private theorem computed1952 : computed 1952 2208 = 5022307988842196 := by fourth_kernel_rfl
private theorem computed2208 : computed 2208 2464 = 4925650614690404 := by fourth_kernel_rfl
private theorem computed2464 : computed 2464 2720 = 4187226574773494 := by fourth_kernel_rfl
private theorem computed2720 : computed 2720 2976 = 3744699685776890 := by fourth_kernel_rfl
private theorem computed2976 : computed 2976 3232 = 3020026701204351 := by fourth_kernel_rfl
private theorem computed3232 : computed 3232 3488 = 3017238493790001 := by fourth_kernel_rfl
private theorem computed3488 : computed 3488 3744 = 3290762978797974 := by fourth_kernel_rfl
private theorem computed3744 : computed 3744 4000 = 2470236437860990 := by fourth_kernel_rfl
private theorem computed4000 : computed 4000 4256 = 2746008370754210 := by fourth_kernel_rfl
private theorem computed4256 : computed 4256 4512 = 2201849727619453 := by fourth_kernel_rfl
private theorem computed4512 : computed 4512 4768 = 2239871748951227 := by fourth_kernel_rfl
private theorem computed4768 : computed 4768 5024 = 2337287302331221 := by fourth_kernel_rfl
private theorem computed5024 : computed 5024 5280 = 1758970361009487 := by fourth_kernel_rfl
private theorem computed5280 : computed 5280 5536 = 2067481143943288 := by fourth_kernel_rfl
private theorem computed5536 : computed 5536 5792 = 1736428102528766 := by fourth_kernel_rfl
private theorem computed5792 : computed 5792 6048 = 1730880223759150 := by fourth_kernel_rfl
private theorem computed6048 : computed 6048 6304 = 1774521214345750 := by fourth_kernel_rfl
private theorem computed6304 : computed 6304 6560 = 1491841524762527 := by fourth_kernel_rfl
private theorem computed6560 : computed 6560 6816 = 1545465601593951 := by fourth_kernel_rfl
private theorem computed6816 : computed 6816 7072 = 1645902497810324 := by fourth_kernel_rfl
private theorem computed7072 : computed 7072 7328 = 1241647985918831 := by fourth_kernel_rfl
private theorem computed7328 : computed 7328 7584 = 1441292520391100 := by fourth_kernel_rfl
private theorem computed7584 : computed 7584 7840 = 1261308303061516 := by fourth_kernel_rfl
private theorem computed7840 : computed 7840 8096 = 1268482880557971 := by fourth_kernel_rfl
private theorem computed8096 : computed 8096 8352 = 1189192603063729 := by fourth_kernel_rfl
private theorem computed8352 : computed 8352 8608 = 1114031488657581 := by fourth_kernel_rfl
private theorem computed8608 : computed 8608 8864 = 1416075319754479 := by fourth_kernel_rfl
private theorem computed8864 : computed 8864 9120 = 1013855697998050 := by fourth_kernel_rfl
private theorem computed9120 : computed 9120 9376 = 1146319431216610 := by fourth_kernel_rfl
private theorem computed9376 : computed 9376 9632 = 1193246315946503 := by fourth_kernel_rfl

theorem part00 : computed 1440 9632 = 78468915261643126 := by
  have s0 := computed1440
  have s1 : computed 1440 1952 = 13228805419931102 :=
    add (b := 1696) (by decide) (by decide) s0 computed1696 (by decide)
  have s2 : computed 1440 2208 = 18251113408773298 :=
    add (b := 1952) (by decide) (by decide) s1 computed1952 (by decide)
  have s3 : computed 1440 2464 = 23176764023463702 :=
    add (b := 2208) (by decide) (by decide) s2 computed2208 (by decide)
  have s4 : computed 1440 2720 = 27363990598237196 :=
    add (b := 2464) (by decide) (by decide) s3 computed2464 (by decide)
  have s5 : computed 1440 2976 = 31108690284014086 :=
    add (b := 2720) (by decide) (by decide) s4 computed2720 (by decide)
  have s6 : computed 1440 3232 = 34128716985218437 :=
    add (b := 2976) (by decide) (by decide) s5 computed2976 (by decide)
  have s7 : computed 1440 3488 = 37145955479008438 :=
    add (b := 3232) (by decide) (by decide) s6 computed3232 (by decide)
  have s8 : computed 1440 3744 = 40436718457806412 :=
    add (b := 3488) (by decide) (by decide) s7 computed3488 (by decide)
  have s9 : computed 1440 4000 = 42906954895667402 :=
    add (b := 3744) (by decide) (by decide) s8 computed3744 (by decide)
  have s10 : computed 1440 4256 = 45652963266421612 :=
    add (b := 4000) (by decide) (by decide) s9 computed4000 (by decide)
  have s11 : computed 1440 4512 = 47854812994041065 :=
    add (b := 4256) (by decide) (by decide) s10 computed4256 (by decide)
  have s12 : computed 1440 4768 = 50094684742992292 :=
    add (b := 4512) (by decide) (by decide) s11 computed4512 (by decide)
  have s13 : computed 1440 5024 = 52431972045323513 :=
    add (b := 4768) (by decide) (by decide) s12 computed4768 (by decide)
  have s14 : computed 1440 5280 = 54190942406333000 :=
    add (b := 5024) (by decide) (by decide) s13 computed5024 (by decide)
  have s15 : computed 1440 5536 = 56258423550276288 :=
    add (b := 5280) (by decide) (by decide) s14 computed5280 (by decide)
  have s16 : computed 1440 5792 = 57994851652805054 :=
    add (b := 5536) (by decide) (by decide) s15 computed5536 (by decide)
  have s17 : computed 1440 6048 = 59725731876564204 :=
    add (b := 5792) (by decide) (by decide) s16 computed5792 (by decide)
  have s18 : computed 1440 6304 = 61500253090909954 :=
    add (b := 6048) (by decide) (by decide) s17 computed6048 (by decide)
  have s19 : computed 1440 6560 = 62992094615672481 :=
    add (b := 6304) (by decide) (by decide) s18 computed6304 (by decide)
  have s20 : computed 1440 6816 = 64537560217266432 :=
    add (b := 6560) (by decide) (by decide) s19 computed6560 (by decide)
  have s21 : computed 1440 7072 = 66183462715076756 :=
    add (b := 6816) (by decide) (by decide) s20 computed6816 (by decide)
  have s22 : computed 1440 7328 = 67425110700995587 :=
    add (b := 7072) (by decide) (by decide) s21 computed7072 (by decide)
  have s23 : computed 1440 7584 = 68866403221386687 :=
    add (b := 7328) (by decide) (by decide) s22 computed7328 (by decide)
  have s24 : computed 1440 7840 = 70127711524448203 :=
    add (b := 7584) (by decide) (by decide) s23 computed7584 (by decide)
  have s25 : computed 1440 8096 = 71396194405006174 :=
    add (b := 7840) (by decide) (by decide) s24 computed7840 (by decide)
  have s26 : computed 1440 8352 = 72585387008069903 :=
    add (b := 8096) (by decide) (by decide) s25 computed8096 (by decide)
  have s27 : computed 1440 8608 = 73699418496727484 :=
    add (b := 8352) (by decide) (by decide) s26 computed8352 (by decide)
  have s28 : computed 1440 8864 = 75115493816481963 :=
    add (b := 8608) (by decide) (by decide) s27 computed8608 (by decide)
  have s29 : computed 1440 9120 = 76129349514480013 :=
    add (b := 8864) (by decide) (by decide) s28 computed8864 (by decide)
  have s30 : computed 1440 9376 = 77275668945696623 :=
    add (b := 9120) (by decide) (by decide) s29 computed9120 (by decide)
  have s31 : computed 1440 9632 = 78468915261643126 :=
    add (b := 9376) (by decide) (by decide) s30 computed9376 (by decide)
  exact s31

#print axioms part00

end OMA.S_mo_212985.SixthSemiprime


set_option maxRecDepth 160000
set_option maxHeartbeats 0

namespace OMA.S_mo_212985.SixthSemiprime


private theorem computed9632 : computed 9632 9888 = 1124579746639547 := by fourth_kernel_rfl
private theorem computed9888 : computed 9888 10144 = 914621337685358 := by fourth_kernel_rfl
private theorem computed10144 : computed 10144 10400 = 1038814659460050 := by fourth_kernel_rfl
private theorem computed10400 : computed 10400 10656 = 875596812964936 := by fourth_kernel_rfl
private theorem computed10656 : computed 10656 10912 = 959217024528259 := by fourth_kernel_rfl
private theorem computed10912 : computed 10912 11168 = 837839954430152 := by fourth_kernel_rfl
private theorem computed11168 : computed 11168 11424 = 852730407829698 := by fourth_kernel_rfl
private theorem computed11424 : computed 11424 11680 = 740065499464042 := by fourth_kernel_rfl
private theorem computed11680 : computed 11680 11936 = 913591730625810 := by fourth_kernel_rfl
private theorem computed11936 : computed 11936 12192 = 834552423457093 := by fourth_kernel_rfl
private theorem computed12192 : computed 12192 12448 = 847584991584309 := by fourth_kernel_rfl
private theorem computed12448 : computed 12448 12704 = 950284602400377 := by fourth_kernel_rfl
private theorem computed12704 : computed 12704 12960 = 758311558800646 := by fourth_kernel_rfl
private theorem computed12960 : computed 12960 13216 = 773757682791274 := by fourth_kernel_rfl
private theorem computed13216 : computed 13216 13472 = 759166321191302 := by fourth_kernel_rfl
private theorem computed13472 : computed 13472 13728 = 744470392689980 := by fourth_kernel_rfl
private theorem computed13728 : computed 13728 13984 = 705894088102262 := by fourth_kernel_rfl
private theorem computed13984 : computed 13984 14240 = 588033304520867 := by fourth_kernel_rfl
private theorem computed14240 : computed 14240 14496 = 681680124577509 := by fourth_kernel_rfl
private theorem computed14496 : computed 14496 14752 = 747538055441447 := by fourth_kernel_rfl
private theorem computed14752 : computed 14752 15008 = 686050360815963 := by fourth_kernel_rfl
private theorem computed15008 : computed 15008 15264 = 674380059174546 := by fourth_kernel_rfl
private theorem computed15264 : computed 15264 15520 = 738472249070206 := by fourth_kernel_rfl
private theorem computed15520 : computed 15520 15776 = 701652487377616 := by fourth_kernel_rfl
private theorem computed15776 : computed 15776 16032 = 572639541900446 := by fourth_kernel_rfl
private theorem computed16032 : computed 16032 16288 = 633911550454730 := by fourth_kernel_rfl
private theorem computed16288 : computed 16288 16544 = 531392553556466 := by fourth_kernel_rfl
private theorem computed16544 : computed 16544 16800 = 569520967416723 := by fourth_kernel_rfl
private theorem computed16800 : computed 16800 17056 = 649695596582449 := by fourth_kernel_rfl
private theorem computed17056 : computed 17056 17312 = 464226924746770 := by fourth_kernel_rfl
private theorem computed17312 : computed 17312 17568 = 632375433393983 := by fourth_kernel_rfl
private theorem computed17568 : computed 17568 17824 = 537376013372558 := by fourth_kernel_rfl

theorem part01 : computed 9632 17824 = 24040024457047374 := by
  have s0 := computed9632
  have s1 : computed 9632 10144 = 2039201084324905 :=
    add (b := 9888) (by decide) (by decide) s0 computed9888 (by decide)
  have s2 : computed 9632 10400 = 3078015743784955 :=
    add (b := 10144) (by decide) (by decide) s1 computed10144 (by decide)
  have s3 : computed 9632 10656 = 3953612556749891 :=
    add (b := 10400) (by decide) (by decide) s2 computed10400 (by decide)
  have s4 : computed 9632 10912 = 4912829581278150 :=
    add (b := 10656) (by decide) (by decide) s3 computed10656 (by decide)
  have s5 : computed 9632 11168 = 5750669535708302 :=
    add (b := 10912) (by decide) (by decide) s4 computed10912 (by decide)
  have s6 : computed 9632 11424 = 6603399943538000 :=
    add (b := 11168) (by decide) (by decide) s5 computed11168 (by decide)
  have s7 : computed 9632 11680 = 7343465443002042 :=
    add (b := 11424) (by decide) (by decide) s6 computed11424 (by decide)
  have s8 : computed 9632 11936 = 8257057173627852 :=
    add (b := 11680) (by decide) (by decide) s7 computed11680 (by decide)
  have s9 : computed 9632 12192 = 9091609597084945 :=
    add (b := 11936) (by decide) (by decide) s8 computed11936 (by decide)
  have s10 : computed 9632 12448 = 9939194588669254 :=
    add (b := 12192) (by decide) (by decide) s9 computed12192 (by decide)
  have s11 : computed 9632 12704 = 10889479191069631 :=
    add (b := 12448) (by decide) (by decide) s10 computed12448 (by decide)
  have s12 : computed 9632 12960 = 11647790749870277 :=
    add (b := 12704) (by decide) (by decide) s11 computed12704 (by decide)
  have s13 : computed 9632 13216 = 12421548432661551 :=
    add (b := 12960) (by decide) (by decide) s12 computed12960 (by decide)
  have s14 : computed 9632 13472 = 13180714753852853 :=
    add (b := 13216) (by decide) (by decide) s13 computed13216 (by decide)
  have s15 : computed 9632 13728 = 13925185146542833 :=
    add (b := 13472) (by decide) (by decide) s14 computed13472 (by decide)
  have s16 : computed 9632 13984 = 14631079234645095 :=
    add (b := 13728) (by decide) (by decide) s15 computed13728 (by decide)
  have s17 : computed 9632 14240 = 15219112539165962 :=
    add (b := 13984) (by decide) (by decide) s16 computed13984 (by decide)
  have s18 : computed 9632 14496 = 15900792663743471 :=
    add (b := 14240) (by decide) (by decide) s17 computed14240 (by decide)
  have s19 : computed 9632 14752 = 16648330719184918 :=
    add (b := 14496) (by decide) (by decide) s18 computed14496 (by decide)
  have s20 : computed 9632 15008 = 17334381080000881 :=
    add (b := 14752) (by decide) (by decide) s19 computed14752 (by decide)
  have s21 : computed 9632 15264 = 18008761139175427 :=
    add (b := 15008) (by decide) (by decide) s20 computed15008 (by decide)
  have s22 : computed 9632 15520 = 18747233388245633 :=
    add (b := 15264) (by decide) (by decide) s21 computed15264 (by decide)
  have s23 : computed 9632 15776 = 19448885875623249 :=
    add (b := 15520) (by decide) (by decide) s22 computed15520 (by decide)
  have s24 : computed 9632 16032 = 20021525417523695 :=
    add (b := 15776) (by decide) (by decide) s23 computed15776 (by decide)
  have s25 : computed 9632 16288 = 20655436967978425 :=
    add (b := 16032) (by decide) (by decide) s24 computed16032 (by decide)
  have s26 : computed 9632 16544 = 21186829521534891 :=
    add (b := 16288) (by decide) (by decide) s25 computed16288 (by decide)
  have s27 : computed 9632 16800 = 21756350488951614 :=
    add (b := 16544) (by decide) (by decide) s26 computed16544 (by decide)
  have s28 : computed 9632 17056 = 22406046085534063 :=
    add (b := 16800) (by decide) (by decide) s27 computed16800 (by decide)
  have s29 : computed 9632 17312 = 22870273010280833 :=
    add (b := 17056) (by decide) (by decide) s28 computed17056 (by decide)
  have s30 : computed 9632 17568 = 23502648443674816 :=
    add (b := 17312) (by decide) (by decide) s29 computed17312 (by decide)
  have s31 : computed 9632 17824 = 24040024457047374 :=
    add (b := 17568) (by decide) (by decide) s30 computed17568 (by decide)
  exact s31

#print axioms part01

end OMA.S_mo_212985.SixthSemiprime


set_option maxRecDepth 160000
set_option maxHeartbeats 0

namespace OMA.S_mo_212985.SixthSemiprime


private theorem computed17824 : computed 17824 18080 = 614742353332251 := by fourth_kernel_rfl
private theorem computed18080 : computed 18080 18336 = 606972369923566 := by fourth_kernel_rfl
private theorem computed18336 : computed 18336 18592 = 537047853255475 := by fourth_kernel_rfl
private theorem computed18592 : computed 18592 18848 = 407487325639259 := by fourth_kernel_rfl
private theorem computed18848 : computed 18848 19104 = 442489196967095 := by fourth_kernel_rfl
private theorem computed19104 : computed 19104 19360 = 437301839897657 := by fourth_kernel_rfl
private theorem computed19360 : computed 19360 19616 = 667231155180472 := by fourth_kernel_rfl
private theorem computed19616 : computed 19616 19872 = 444505518041896 := by fourth_kernel_rfl
private theorem computed19872 : computed 19872 20128 = 534045881942120 := by fourth_kernel_rfl
private theorem computed20128 : computed 20128 20384 = 489798867527530 := by fourth_kernel_rfl
private theorem computed20384 : computed 20384 20640 = 446523010642258 := by fourth_kernel_rfl
private theorem computed20640 : computed 20640 20896 = 422880343122066 := by fourth_kernel_rfl
private theorem computed20896 : computed 20896 21152 = 509171237838561 := by fourth_kernel_rfl
private theorem computed21152 : computed 21152 21408 = 484363168006948 := by fourth_kernel_rfl
private theorem computed21408 : computed 21408 21664 = 496053470055866 := by fourth_kernel_rfl
private theorem computed21664 : computed 21664 21920 = 437722798665129 := by fourth_kernel_rfl
private theorem computed21920 : computed 21920 22176 = 517909569886300 := by fourth_kernel_rfl
private theorem computed22176 : computed 22176 22432 = 358592400583569 := by fourth_kernel_rfl
private theorem computed22432 : computed 22432 22688 = 421898847940194 := by fourth_kernel_rfl
private theorem computed22688 : computed 22688 22944 = 450593464324865 := by fourth_kernel_rfl
private theorem computed22944 : computed 22944 23200 = 461664417171632 := by fourth_kernel_rfl
private theorem computed23200 : computed 23200 23456 = 358327727682143 := by fourth_kernel_rfl
private theorem computed23456 : computed 23456 23712 = 434620268160487 := by fourth_kernel_rfl
private theorem computed23712 : computed 23712 23968 = 429769696473612 := by fourth_kernel_rfl
private theorem computed23968 : computed 23968 24224 = 487698302687775 := by fourth_kernel_rfl
private theorem computed24224 : computed 24224 24480 = 326307747604302 := by fourth_kernel_rfl
private theorem computed24480 : computed 24480 24736 = 322579535565682 := by fourth_kernel_rfl
private theorem computed24736 : computed 24736 24992 = 379036749967967 := by fourth_kernel_rfl
private theorem computed24992 : computed 24992 25248 = 359841325557672 := by fourth_kernel_rfl
private theorem computed25248 : computed 25248 25504 = 356056584794276 := by fourth_kernel_rfl
private theorem computed25504 : computed 25504 25760 = 381335272780568 := by fourth_kernel_rfl
private theorem computed25760 : computed 25760 26016 = 362326345726787 := by fourth_kernel_rfl

theorem part02 : computed 17824 26016 = 14386894646945980 := by
  have s0 := computed17824
  have s1 : computed 17824 18336 = 1221714723255817 :=
    add (b := 18080) (by decide) (by decide) s0 computed18080 (by decide)
  have s2 : computed 17824 18592 = 1758762576511292 :=
    add (b := 18336) (by decide) (by decide) s1 computed18336 (by decide)
  have s3 : computed 17824 18848 = 2166249902150551 :=
    add (b := 18592) (by decide) (by decide) s2 computed18592 (by decide)
  have s4 : computed 17824 19104 = 2608739099117646 :=
    add (b := 18848) (by decide) (by decide) s3 computed18848 (by decide)
  have s5 : computed 17824 19360 = 3046040939015303 :=
    add (b := 19104) (by decide) (by decide) s4 computed19104 (by decide)
  have s6 : computed 17824 19616 = 3713272094195775 :=
    add (b := 19360) (by decide) (by decide) s5 computed19360 (by decide)
  have s7 : computed 17824 19872 = 4157777612237671 :=
    add (b := 19616) (by decide) (by decide) s6 computed19616 (by decide)
  have s8 : computed 17824 20128 = 4691823494179791 :=
    add (b := 19872) (by decide) (by decide) s7 computed19872 (by decide)
  have s9 : computed 17824 20384 = 5181622361707321 :=
    add (b := 20128) (by decide) (by decide) s8 computed20128 (by decide)
  have s10 : computed 17824 20640 = 5628145372349579 :=
    add (b := 20384) (by decide) (by decide) s9 computed20384 (by decide)
  have s11 : computed 17824 20896 = 6051025715471645 :=
    add (b := 20640) (by decide) (by decide) s10 computed20640 (by decide)
  have s12 : computed 17824 21152 = 6560196953310206 :=
    add (b := 20896) (by decide) (by decide) s11 computed20896 (by decide)
  have s13 : computed 17824 21408 = 7044560121317154 :=
    add (b := 21152) (by decide) (by decide) s12 computed21152 (by decide)
  have s14 : computed 17824 21664 = 7540613591373020 :=
    add (b := 21408) (by decide) (by decide) s13 computed21408 (by decide)
  have s15 : computed 17824 21920 = 7978336390038149 :=
    add (b := 21664) (by decide) (by decide) s14 computed21664 (by decide)
  have s16 : computed 17824 22176 = 8496245959924449 :=
    add (b := 21920) (by decide) (by decide) s15 computed21920 (by decide)
  have s17 : computed 17824 22432 = 8854838360508018 :=
    add (b := 22176) (by decide) (by decide) s16 computed22176 (by decide)
  have s18 : computed 17824 22688 = 9276737208448212 :=
    add (b := 22432) (by decide) (by decide) s17 computed22432 (by decide)
  have s19 : computed 17824 22944 = 9727330672773077 :=
    add (b := 22688) (by decide) (by decide) s18 computed22688 (by decide)
  have s20 : computed 17824 23200 = 10188995089944709 :=
    add (b := 22944) (by decide) (by decide) s19 computed22944 (by decide)
  have s21 : computed 17824 23456 = 10547322817626852 :=
    add (b := 23200) (by decide) (by decide) s20 computed23200 (by decide)
  have s22 : computed 17824 23712 = 10981943085787339 :=
    add (b := 23456) (by decide) (by decide) s21 computed23456 (by decide)
  have s23 : computed 17824 23968 = 11411712782260951 :=
    add (b := 23712) (by decide) (by decide) s22 computed23712 (by decide)
  have s24 : computed 17824 24224 = 11899411084948726 :=
    add (b := 23968) (by decide) (by decide) s23 computed23968 (by decide)
  have s25 : computed 17824 24480 = 12225718832553028 :=
    add (b := 24224) (by decide) (by decide) s24 computed24224 (by decide)
  have s26 : computed 17824 24736 = 12548298368118710 :=
    add (b := 24480) (by decide) (by decide) s25 computed24480 (by decide)
  have s27 : computed 17824 24992 = 12927335118086677 :=
    add (b := 24736) (by decide) (by decide) s26 computed24736 (by decide)
  have s28 : computed 17824 25248 = 13287176443644349 :=
    add (b := 24992) (by decide) (by decide) s27 computed24992 (by decide)
  have s29 : computed 17824 25504 = 13643233028438625 :=
    add (b := 25248) (by decide) (by decide) s28 computed25248 (by decide)
  have s30 : computed 17824 25760 = 14024568301219193 :=
    add (b := 25504) (by decide) (by decide) s29 computed25504 (by decide)
  have s31 : computed 17824 26016 = 14386894646945980 :=
    add (b := 25760) (by decide) (by decide) s30 computed25760 (by decide)
  exact s31

#print axioms part02

end OMA.S_mo_212985.SixthSemiprime


set_option maxRecDepth 160000
set_option maxHeartbeats 0

namespace OMA.S_mo_212985.SixthSemiprime


private theorem computed26016 : computed 26016 26272 = 386988952340701 := by fourth_kernel_rfl
private theorem computed26272 : computed 26272 26528 = 340381978071244 := by fourth_kernel_rfl
private theorem computed26528 : computed 26528 26784 = 378357361149674 := by fourth_kernel_rfl
private theorem computed26784 : computed 26784 27040 = 346625220077402 := by fourth_kernel_rfl
private theorem computed27040 : computed 27040 27296 = 329333229882178 := by fourth_kernel_rfl
private theorem computed27296 : computed 27296 27552 = 298080388348660 := by fourth_kernel_rfl
private theorem computed27552 : computed 27552 27808 = 348197963395966 := by fourth_kernel_rfl
private theorem computed27808 : computed 27808 28064 = 331889704343116 := by fourth_kernel_rfl
private theorem computed28064 : computed 28064 28320 = 314736180081992 := by fourth_kernel_rfl
private theorem computed28320 : computed 28320 28576 = 311095453732598 := by fourth_kernel_rfl
private theorem computed28576 : computed 28576 28832 = 384802927905252 := by fourth_kernel_rfl
private theorem computed28832 : computed 28832 29088 = 292006099888576 := by fourth_kernel_rfl
private theorem computed29088 : computed 29088 29344 = 326480597306005 := by fourth_kernel_rfl
private theorem computed29344 : computed 29344 29600 = 309860614789538 := by fourth_kernel_rfl
private theorem computed29600 : computed 29600 29856 = 245177515757993 := by fourth_kernel_rfl
private theorem computed29856 : computed 29856 30112 = 278958129755977 := by fourth_kernel_rfl
private theorem computed30112 : computed 30112 30368 = 311593132182246 := by fourth_kernel_rfl
private theorem computed30368 : computed 30368 30624 = 237132826845391 := by fourth_kernel_rfl
private theorem computed30624 : computed 30624 30880 = 328427706043389 := by fourth_kernel_rfl
private theorem computed30880 : computed 30880 31136 = 255279769824960 := by fourth_kernel_rfl
private theorem computed31136 : computed 31136 31392 = 355473342610923 := by fourth_kernel_rfl
private theorem computed31392 : computed 31392 31648 = 226226576539918 := by fourth_kernel_rfl
private theorem computed31648 : computed 31648 31904 = 257412079131743 := by fourth_kernel_rfl
private theorem computed31904 : computed 31904 32160 = 265289804599918 := by fourth_kernel_rfl
private theorem computed32160 : computed 32160 32416 = 316112138398814 := by fourth_kernel_rfl
private theorem computed32416 : computed 32416 32672 = 280117790411506 := by fourth_kernel_rfl
private theorem computed32672 : computed 32672 32928 = 244878241721794 := by fourth_kernel_rfl
private theorem computed32928 : computed 32928 33184 = 294726186986399 := by fourth_kernel_rfl
private theorem computed33184 : computed 33184 33440 = 248946923978751 := by fourth_kernel_rfl
private theorem computed33440 : computed 33440 33696 = 286598168655870 := by fourth_kernel_rfl
private theorem computed33696 : computed 33696 33952 = 273392315123775 := by fourth_kernel_rfl
private theorem computed33952 : computed 33952 34208 = 180088069796861 := by fourth_kernel_rfl

theorem part03 : computed 26016 34208 = 9584667389679130 := by
  have s0 := computed26016
  have s1 : computed 26016 26528 = 727370930411945 :=
    add (b := 26272) (by decide) (by decide) s0 computed26272 (by decide)
  have s2 : computed 26016 26784 = 1105728291561619 :=
    add (b := 26528) (by decide) (by decide) s1 computed26528 (by decide)
  have s3 : computed 26016 27040 = 1452353511639021 :=
    add (b := 26784) (by decide) (by decide) s2 computed26784 (by decide)
  have s4 : computed 26016 27296 = 1781686741521199 :=
    add (b := 27040) (by decide) (by decide) s3 computed27040 (by decide)
  have s5 : computed 26016 27552 = 2079767129869859 :=
    add (b := 27296) (by decide) (by decide) s4 computed27296 (by decide)
  have s6 : computed 26016 27808 = 2427965093265825 :=
    add (b := 27552) (by decide) (by decide) s5 computed27552 (by decide)
  have s7 : computed 26016 28064 = 2759854797608941 :=
    add (b := 27808) (by decide) (by decide) s6 computed27808 (by decide)
  have s8 : computed 26016 28320 = 3074590977690933 :=
    add (b := 28064) (by decide) (by decide) s7 computed28064 (by decide)
  have s9 : computed 26016 28576 = 3385686431423531 :=
    add (b := 28320) (by decide) (by decide) s8 computed28320 (by decide)
  have s10 : computed 26016 28832 = 3770489359328783 :=
    add (b := 28576) (by decide) (by decide) s9 computed28576 (by decide)
  have s11 : computed 26016 29088 = 4062495459217359 :=
    add (b := 28832) (by decide) (by decide) s10 computed28832 (by decide)
  have s12 : computed 26016 29344 = 4388976056523364 :=
    add (b := 29088) (by decide) (by decide) s11 computed29088 (by decide)
  have s13 : computed 26016 29600 = 4698836671312902 :=
    add (b := 29344) (by decide) (by decide) s12 computed29344 (by decide)
  have s14 : computed 26016 29856 = 4944014187070895 :=
    add (b := 29600) (by decide) (by decide) s13 computed29600 (by decide)
  have s15 : computed 26016 30112 = 5222972316826872 :=
    add (b := 29856) (by decide) (by decide) s14 computed29856 (by decide)
  have s16 : computed 26016 30368 = 5534565449009118 :=
    add (b := 30112) (by decide) (by decide) s15 computed30112 (by decide)
  have s17 : computed 26016 30624 = 5771698275854509 :=
    add (b := 30368) (by decide) (by decide) s16 computed30368 (by decide)
  have s18 : computed 26016 30880 = 6100125981897898 :=
    add (b := 30624) (by decide) (by decide) s17 computed30624 (by decide)
  have s19 : computed 26016 31136 = 6355405751722858 :=
    add (b := 30880) (by decide) (by decide) s18 computed30880 (by decide)
  have s20 : computed 26016 31392 = 6710879094333781 :=
    add (b := 31136) (by decide) (by decide) s19 computed31136 (by decide)
  have s21 : computed 26016 31648 = 6937105670873699 :=
    add (b := 31392) (by decide) (by decide) s20 computed31392 (by decide)
  have s22 : computed 26016 31904 = 7194517750005442 :=
    add (b := 31648) (by decide) (by decide) s21 computed31648 (by decide)
  have s23 : computed 26016 32160 = 7459807554605360 :=
    add (b := 31904) (by decide) (by decide) s22 computed31904 (by decide)
  have s24 : computed 26016 32416 = 7775919693004174 :=
    add (b := 32160) (by decide) (by decide) s23 computed32160 (by decide)
  have s25 : computed 26016 32672 = 8056037483415680 :=
    add (b := 32416) (by decide) (by decide) s24 computed32416 (by decide)
  have s26 : computed 26016 32928 = 8300915725137474 :=
    add (b := 32672) (by decide) (by decide) s25 computed32672 (by decide)
  have s27 : computed 26016 33184 = 8595641912123873 :=
    add (b := 32928) (by decide) (by decide) s26 computed32928 (by decide)
  have s28 : computed 26016 33440 = 8844588836102624 :=
    add (b := 33184) (by decide) (by decide) s27 computed33184 (by decide)
  have s29 : computed 26016 33696 = 9131187004758494 :=
    add (b := 33440) (by decide) (by decide) s28 computed33440 (by decide)
  have s30 : computed 26016 33952 = 9404579319882269 :=
    add (b := 33696) (by decide) (by decide) s29 computed33696 (by decide)
  have s31 : computed 26016 34208 = 9584667389679130 :=
    add (b := 33952) (by decide) (by decide) s30 computed33952 (by decide)
  exact s31

#print axioms part03

end OMA.S_mo_212985.SixthSemiprime


set_option maxRecDepth 160000
set_option maxHeartbeats 0

namespace OMA.S_mo_212985.SixthSemiprime


private theorem computed34208 : computed 34208 34464 = 266895380202645 := by fourth_kernel_rfl
private theorem computed34464 : computed 34464 34720 = 263510785226885 := by fourth_kernel_rfl
private theorem computed34720 : computed 34720 34976 = 231308856896682 := by fourth_kernel_rfl
private theorem computed34976 : computed 34976 35232 = 218767099868556 := by fourth_kernel_rfl
private theorem computed35232 : computed 35232 35488 = 216133821980432 := by fourth_kernel_rfl
private theorem computed35488 : computed 35488 35744 = 185789761461880 := by fourth_kernel_rfl
private theorem computed35744 : computed 35744 36000 = 247427859047705 := by fourth_kernel_rfl
private theorem computed36000 : computed 36000 36256 = 208205193076427 := by fourth_kernel_rfl
private theorem computed36256 : computed 36256 36512 = 205271691016315 := by fourth_kernel_rfl
private theorem computed36512 : computed 36512 36768 = 246276687457709 := by fourth_kernel_rfl
private theorem computed36768 : computed 36768 37024 = 251160977195983 := by fourth_kernel_rfl
private theorem computed37024 : computed 37024 37280 = 179122084259635 := by fourth_kernel_rfl
private theorem computed37280 : computed 37280 37536 = 210177024111722 := by fourth_kernel_rfl
private theorem computed37536 : computed 37536 37792 = 199132915100847 := by fourth_kernel_rfl
private theorem computed37792 : computed 37792 38048 = 188018947939967 := by fourth_kernel_rfl
private theorem computed38048 : computed 38048 38304 = 185360801753072 := by fourth_kernel_rfl
private theorem computed38304 : computed 38304 38560 = 143276048416587 := by fourth_kernel_rfl
private theorem computed38560 : computed 38560 38816 = 218963813874412 := by fourth_kernel_rfl
private theorem computed38816 : computed 38816 39072 = 177210661775860 := by fourth_kernel_rfl
private theorem computed39072 : computed 39072 39328 = 212466088421343 := by fourth_kernel_rfl
private theorem computed39328 : computed 39328 39584 = 179220123085267 := by fourth_kernel_rfl
private theorem computed39584 : computed 39584 39840 = 168810152526849 := by fourth_kernel_rfl
private theorem computed39840 : computed 39840 40096 = 173518785087892 := by fourth_kernel_rfl
private theorem computed40096 : computed 40096 40352 = 156397211007938 := by fourth_kernel_rfl
private theorem computed40352 : computed 40352 40608 = 160650579720839 := by fourth_kernel_rfl
private theorem computed40608 : computed 40608 40864 = 158056306274398 := by fourth_kernel_rfl
private theorem computed40864 : computed 40864 41120 = 155513447631686 := by fourth_kernel_rfl
private theorem computed41120 : computed 41120 41376 = 172856797770705 := by fourth_kernel_rfl
private theorem computed41376 : computed 41376 41632 = 175766156026715 := by fourth_kernel_rfl
private theorem computed41632 : computed 41632 41888 = 146910435707714 := by fourth_kernel_rfl
private theorem computed41888 : computed 41888 42144 = 168935790420309 := by fourth_kernel_rfl
private theorem computed42144 : computed 42144 42400 = 165398605511143 := by fourth_kernel_rfl

theorem part04 : computed 34208 42400 = 6236510889856119 := by
  have s0 := computed34208
  have s1 : computed 34208 34720 = 530406165429530 :=
    add (b := 34464) (by decide) (by decide) s0 computed34464 (by decide)
  have s2 : computed 34208 34976 = 761715022326212 :=
    add (b := 34720) (by decide) (by decide) s1 computed34720 (by decide)
  have s3 : computed 34208 35232 = 980482122194768 :=
    add (b := 34976) (by decide) (by decide) s2 computed34976 (by decide)
  have s4 : computed 34208 35488 = 1196615944175200 :=
    add (b := 35232) (by decide) (by decide) s3 computed35232 (by decide)
  have s5 : computed 34208 35744 = 1382405705637080 :=
    add (b := 35488) (by decide) (by decide) s4 computed35488 (by decide)
  have s6 : computed 34208 36000 = 1629833564684785 :=
    add (b := 35744) (by decide) (by decide) s5 computed35744 (by decide)
  have s7 : computed 34208 36256 = 1838038757761212 :=
    add (b := 36000) (by decide) (by decide) s6 computed36000 (by decide)
  have s8 : computed 34208 36512 = 2043310448777527 :=
    add (b := 36256) (by decide) (by decide) s7 computed36256 (by decide)
  have s9 : computed 34208 36768 = 2289587136235236 :=
    add (b := 36512) (by decide) (by decide) s8 computed36512 (by decide)
  have s10 : computed 34208 37024 = 2540748113431219 :=
    add (b := 36768) (by decide) (by decide) s9 computed36768 (by decide)
  have s11 : computed 34208 37280 = 2719870197690854 :=
    add (b := 37024) (by decide) (by decide) s10 computed37024 (by decide)
  have s12 : computed 34208 37536 = 2930047221802576 :=
    add (b := 37280) (by decide) (by decide) s11 computed37280 (by decide)
  have s13 : computed 34208 37792 = 3129180136903423 :=
    add (b := 37536) (by decide) (by decide) s12 computed37536 (by decide)
  have s14 : computed 34208 38048 = 3317199084843390 :=
    add (b := 37792) (by decide) (by decide) s13 computed37792 (by decide)
  have s15 : computed 34208 38304 = 3502559886596462 :=
    add (b := 38048) (by decide) (by decide) s14 computed38048 (by decide)
  have s16 : computed 34208 38560 = 3645835935013049 :=
    add (b := 38304) (by decide) (by decide) s15 computed38304 (by decide)
  have s17 : computed 34208 38816 = 3864799748887461 :=
    add (b := 38560) (by decide) (by decide) s16 computed38560 (by decide)
  have s18 : computed 34208 39072 = 4042010410663321 :=
    add (b := 38816) (by decide) (by decide) s17 computed38816 (by decide)
  have s19 : computed 34208 39328 = 4254476499084664 :=
    add (b := 39072) (by decide) (by decide) s18 computed39072 (by decide)
  have s20 : computed 34208 39584 = 4433696622169931 :=
    add (b := 39328) (by decide) (by decide) s19 computed39328 (by decide)
  have s21 : computed 34208 39840 = 4602506774696780 :=
    add (b := 39584) (by decide) (by decide) s20 computed39584 (by decide)
  have s22 : computed 34208 40096 = 4776025559784672 :=
    add (b := 39840) (by decide) (by decide) s21 computed39840 (by decide)
  have s23 : computed 34208 40352 = 4932422770792610 :=
    add (b := 40096) (by decide) (by decide) s22 computed40096 (by decide)
  have s24 : computed 34208 40608 = 5093073350513449 :=
    add (b := 40352) (by decide) (by decide) s23 computed40352 (by decide)
  have s25 : computed 34208 40864 = 5251129656787847 :=
    add (b := 40608) (by decide) (by decide) s24 computed40608 (by decide)
  have s26 : computed 34208 41120 = 5406643104419533 :=
    add (b := 40864) (by decide) (by decide) s25 computed40864 (by decide)
  have s27 : computed 34208 41376 = 5579499902190238 :=
    add (b := 41120) (by decide) (by decide) s26 computed41120 (by decide)
  have s28 : computed 34208 41632 = 5755266058216953 :=
    add (b := 41376) (by decide) (by decide) s27 computed41376 (by decide)
  have s29 : computed 34208 41888 = 5902176493924667 :=
    add (b := 41632) (by decide) (by decide) s28 computed41632 (by decide)
  have s30 : computed 34208 42144 = 6071112284344976 :=
    add (b := 41888) (by decide) (by decide) s29 computed41888 (by decide)
  have s31 : computed 34208 42400 = 6236510889856119 :=
    add (b := 42144) (by decide) (by decide) s30 computed42144 (by decide)
  exact s31

#print axioms part04

end OMA.S_mo_212985.SixthSemiprime


set_option maxRecDepth 160000
set_option maxHeartbeats 0

namespace OMA.S_mo_212985.SixthSemiprime


private theorem computed42400 : computed 42400 42656 = 156062685928657 := by fourth_kernel_rfl
private theorem computed42656 : computed 42656 42912 = 158570368431153 := by fourth_kernel_rfl
private theorem computed42912 : computed 42912 43168 = 132635426912884 := by fourth_kernel_rfl
private theorem computed43168 : computed 43168 43424 = 107396273446696 := by fourth_kernel_rfl
private theorem computed43424 : computed 43424 43680 = 132826464037188 := by fourth_kernel_rfl
private theorem computed43680 : computed 43680 43936 = 103375820385656 := by fourth_kernel_rfl
private theorem computed43936 : computed 43936 44192 = 154228559576985 := by fourth_kernel_rfl
private theorem computed44192 : computed 44192 44448 = 103814844567072 := by fourth_kernel_rfl
private theorem computed44448 : computed 44448 44704 = 141525854189129 := by fourth_kernel_rfl
private theorem computed44704 : computed 44704 44960 = 118251473058493 := by fourth_kernel_rfl
private theorem computed44960 : computed 44960 45216 = 101205307910261 := by fourth_kernel_rfl
private theorem computed45216 : computed 45216 45472 = 103627342242838 := by fourth_kernel_rfl
private theorem computed45472 : computed 45472 45728 = 105258660596001 := by fourth_kernel_rfl
private theorem computed45728 : computed 45728 45984 = 102413478095598 := by fourth_kernel_rfl
private theorem computed45984 : computed 45984 46240 = 99574333906462 := by fourth_kernel_rfl
private theorem computed46240 : computed 46240 46496 = 92902949861819 := by fourth_kernel_rfl
private theorem computed46496 : computed 46496 46752 = 106943351083319 := by fourth_kernel_rfl
private theorem computed46752 : computed 46752 47008 = 79853414453571 := by fourth_kernel_rfl
private theorem computed47008 : computed 47008 47264 = 80885624456731 := by fourth_kernel_rfl
private theorem computed47264 : computed 47264 47520 = 97132385795630 := by fourth_kernel_rfl
private theorem computed47520 : computed 47520 47776 = 90327565188995 := by fourth_kernel_rfl
private theorem computed47776 : computed 47776 48032 = 90708537396499 := by fourth_kernel_rfl
private theorem computed48032 : computed 48032 48288 = 67213671698391 := by fourth_kernel_rfl
private theorem computed48288 : computed 48288 48544 = 84156832070411 := by fourth_kernel_rfl
private theorem computed48544 : computed 48544 48800 = 71429784548564 := by fourth_kernel_rfl
private theorem computed48800 : computed 48800 49056 = 71870158766357 := by fourth_kernel_rfl
private theorem computed49056 : computed 49056 49312 = 71655250210277 := by fourth_kernel_rfl
private theorem computed49312 : computed 49312 49568 = 71154723934332 := by fourth_kernel_rfl
private theorem computed49568 : computed 49568 49824 = 62528301095655 := by fourth_kernel_rfl
private theorem computed49824 : computed 49824 50080 = 59719297683049 := by fourth_kernel_rfl
private theorem computed50080 : computed 50080 50336 = 58887487861286 := by fourth_kernel_rfl
private theorem computed50336 : computed 50336 50592 = 50927009902088 := by fourth_kernel_rfl

theorem part05 : computed 42400 50592 = 3129063239292047 := by
  have s0 := computed42400
  have s1 : computed 42400 42912 = 314633054359810 :=
    add (b := 42656) (by decide) (by decide) s0 computed42656 (by decide)
  have s2 : computed 42400 43168 = 447268481272694 :=
    add (b := 42912) (by decide) (by decide) s1 computed42912 (by decide)
  have s3 : computed 42400 43424 = 554664754719390 :=
    add (b := 43168) (by decide) (by decide) s2 computed43168 (by decide)
  have s4 : computed 42400 43680 = 687491218756578 :=
    add (b := 43424) (by decide) (by decide) s3 computed43424 (by decide)
  have s5 : computed 42400 43936 = 790867039142234 :=
    add (b := 43680) (by decide) (by decide) s4 computed43680 (by decide)
  have s6 : computed 42400 44192 = 945095598719219 :=
    add (b := 43936) (by decide) (by decide) s5 computed43936 (by decide)
  have s7 : computed 42400 44448 = 1048910443286291 :=
    add (b := 44192) (by decide) (by decide) s6 computed44192 (by decide)
  have s8 : computed 42400 44704 = 1190436297475420 :=
    add (b := 44448) (by decide) (by decide) s7 computed44448 (by decide)
  have s9 : computed 42400 44960 = 1308687770533913 :=
    add (b := 44704) (by decide) (by decide) s8 computed44704 (by decide)
  have s10 : computed 42400 45216 = 1409893078444174 :=
    add (b := 44960) (by decide) (by decide) s9 computed44960 (by decide)
  have s11 : computed 42400 45472 = 1513520420687012 :=
    add (b := 45216) (by decide) (by decide) s10 computed45216 (by decide)
  have s12 : computed 42400 45728 = 1618779081283013 :=
    add (b := 45472) (by decide) (by decide) s11 computed45472 (by decide)
  have s13 : computed 42400 45984 = 1721192559378611 :=
    add (b := 45728) (by decide) (by decide) s12 computed45728 (by decide)
  have s14 : computed 42400 46240 = 1820766893285073 :=
    add (b := 45984) (by decide) (by decide) s13 computed45984 (by decide)
  have s15 : computed 42400 46496 = 1913669843146892 :=
    add (b := 46240) (by decide) (by decide) s14 computed46240 (by decide)
  have s16 : computed 42400 46752 = 2020613194230211 :=
    add (b := 46496) (by decide) (by decide) s15 computed46496 (by decide)
  have s17 : computed 42400 47008 = 2100466608683782 :=
    add (b := 46752) (by decide) (by decide) s16 computed46752 (by decide)
  have s18 : computed 42400 47264 = 2181352233140513 :=
    add (b := 47008) (by decide) (by decide) s17 computed47008 (by decide)
  have s19 : computed 42400 47520 = 2278484618936143 :=
    add (b := 47264) (by decide) (by decide) s18 computed47264 (by decide)
  have s20 : computed 42400 47776 = 2368812184125138 :=
    add (b := 47520) (by decide) (by decide) s19 computed47520 (by decide)
  have s21 : computed 42400 48032 = 2459520721521637 :=
    add (b := 47776) (by decide) (by decide) s20 computed47776 (by decide)
  have s22 : computed 42400 48288 = 2526734393220028 :=
    add (b := 48032) (by decide) (by decide) s21 computed48032 (by decide)
  have s23 : computed 42400 48544 = 2610891225290439 :=
    add (b := 48288) (by decide) (by decide) s22 computed48288 (by decide)
  have s24 : computed 42400 48800 = 2682321009839003 :=
    add (b := 48544) (by decide) (by decide) s23 computed48544 (by decide)
  have s25 : computed 42400 49056 = 2754191168605360 :=
    add (b := 48800) (by decide) (by decide) s24 computed48800 (by decide)
  have s26 : computed 42400 49312 = 2825846418815637 :=
    add (b := 49056) (by decide) (by decide) s25 computed49056 (by decide)
  have s27 : computed 42400 49568 = 2897001142749969 :=
    add (b := 49312) (by decide) (by decide) s26 computed49312 (by decide)
  have s28 : computed 42400 49824 = 2959529443845624 :=
    add (b := 49568) (by decide) (by decide) s27 computed49568 (by decide)
  have s29 : computed 42400 50080 = 3019248741528673 :=
    add (b := 49824) (by decide) (by decide) s28 computed49824 (by decide)
  have s30 : computed 42400 50336 = 3078136229389959 :=
    add (b := 50080) (by decide) (by decide) s29 computed50080 (by decide)
  have s31 : computed 42400 50592 = 3129063239292047 :=
    add (b := 50336) (by decide) (by decide) s30 computed50336 (by decide)
  exact s31

#print axioms part05

end OMA.S_mo_212985.SixthSemiprime


set_option maxRecDepth 160000
set_option maxHeartbeats 0

namespace OMA.S_mo_212985.SixthSemiprime


private theorem computed50592 : computed 50592 50848 = 37558352251782 := by fourth_kernel_rfl
private theorem computed50848 : computed 50848 51104 = 43492562284198 := by fourth_kernel_rfl
private theorem computed51104 : computed 51104 51360 = 46029848100147 := by fourth_kernel_rfl
private theorem computed51360 : computed 51360 51616 = 49123045193744 := by fourth_kernel_rfl
private theorem computed51616 : computed 51616 51872 = 38607735282129 := by fourth_kernel_rfl
private theorem computed51872 : computed 51872 52128 = 31245962523072 := by fourth_kernel_rfl
private theorem computed52128 : computed 52128 52384 = 29547256877895 := by fourth_kernel_rfl
private theorem computed52384 : computed 52384 52640 = 24991967159123 := by fourth_kernel_rfl
private theorem computed52640 : computed 52640 52896 = 22013572172090 := by fourth_kernel_rfl
private theorem computed52896 : computed 52896 53152 = 22381632091902 := by fourth_kernel_rfl
private theorem computed53152 : computed 53152 53408 = 16687562220645 := by fourth_kernel_rfl
private theorem computed53408 : computed 53408 53664 = 13762154770333 := by fourth_kernel_rfl
private theorem computed53664 : computed 53664 53920 = 10034173390343 := by fourth_kernel_rfl
private theorem computed53920 : computed 53920 54176 = 6848013730934 := by fourth_kernel_rfl
private theorem computed54176 : computed 54176 54432 = 3929447494993 := by fourth_kernel_rfl
private theorem computed54432 : computed 54432 54625 = 1196554650516 := by fourth_kernel_rfl

theorem part06 : computed 50592 54625 = 397449840193846 := by
  have s0 := computed50592
  have s1 : computed 50592 51104 = 81050914535980 :=
    add (b := 50848) (by decide) (by decide) s0 computed50848 (by decide)
  have s2 : computed 50592 51360 = 127080762636127 :=
    add (b := 51104) (by decide) (by decide) s1 computed51104 (by decide)
  have s3 : computed 50592 51616 = 176203807829871 :=
    add (b := 51360) (by decide) (by decide) s2 computed51360 (by decide)
  have s4 : computed 50592 51872 = 214811543112000 :=
    add (b := 51616) (by decide) (by decide) s3 computed51616 (by decide)
  have s5 : computed 50592 52128 = 246057505635072 :=
    add (b := 51872) (by decide) (by decide) s4 computed51872 (by decide)
  have s6 : computed 50592 52384 = 275604762512967 :=
    add (b := 52128) (by decide) (by decide) s5 computed52128 (by decide)
  have s7 : computed 50592 52640 = 300596729672090 :=
    add (b := 52384) (by decide) (by decide) s6 computed52384 (by decide)
  have s8 : computed 50592 52896 = 322610301844180 :=
    add (b := 52640) (by decide) (by decide) s7 computed52640 (by decide)
  have s9 : computed 50592 53152 = 344991933936082 :=
    add (b := 52896) (by decide) (by decide) s8 computed52896 (by decide)
  have s10 : computed 50592 53408 = 361679496156727 :=
    add (b := 53152) (by decide) (by decide) s9 computed53152 (by decide)
  have s11 : computed 50592 53664 = 375441650927060 :=
    add (b := 53408) (by decide) (by decide) s10 computed53408 (by decide)
  have s12 : computed 50592 53920 = 385475824317403 :=
    add (b := 53664) (by decide) (by decide) s11 computed53664 (by decide)
  have s13 : computed 50592 54176 = 392323838048337 :=
    add (b := 53920) (by decide) (by decide) s12 computed53920 (by decide)
  have s14 : computed 50592 54432 = 396253285543330 :=
    add (b := 54176) (by decide) (by decide) s13 computed54176 (by decide)
  have s15 : computed 50592 54625 = 397449840193846 :=
    add (b := 54432) (by decide) (by decide) s14 computed54432 (by decide)
  exact s15

#print axioms part06

end OMA.S_mo_212985.SixthSemiprime
