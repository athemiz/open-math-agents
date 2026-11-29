import FifthSemiprimeCore

set_option maxRecDepth 160000
set_option maxHeartbeats 0

namespace OMA.S_mo_212985.FifthSemiprime

private theorem slice1232 : computed 1232 1488 = 3187494528853276 := by fourth_kernel_rfl
private theorem slice1488 : computed 1488 1744 = 2813787452029951 := by fourth_kernel_rfl
private theorem slice1744 : computed 1744 2000 = 2235537950023946 := by fourth_kernel_rfl
private theorem slice2000 : computed 2000 2256 = 1993806429462754 := by fourth_kernel_rfl
private theorem slice2256 : computed 2256 2512 = 1854285429917750 := by fourth_kernel_rfl
private theorem slice2512 : computed 2512 2768 = 1775165638573500 := by fourth_kernel_rfl
private theorem slice2768 : computed 2768 3024 = 1448779071753720 := by fourth_kernel_rfl
private theorem slice3024 : computed 3024 3280 = 1208680997662526 := by fourth_kernel_rfl
private theorem slice3280 : computed 3280 3536 = 1287125100253872 := by fourth_kernel_rfl
private theorem slice3536 : computed 3536 3792 = 1207460654716354 := by fourth_kernel_rfl
private theorem slice3792 : computed 3792 4048 = 1097394390428504 := by fourth_kernel_rfl
private theorem slice4048 : computed 4048 4304 = 1100387521543316 := by fourth_kernel_rfl
private theorem slice4304 : computed 4304 4560 = 850372034621139 := by fourth_kernel_rfl
private theorem slice4560 : computed 4560 4816 = 928709603010562 := by fourth_kernel_rfl
private theorem slice4816 : computed 4816 5072 = 826237715602079 := by fourth_kernel_rfl
private theorem slice5072 : computed 5072 5328 = 764518966543828 := by fourth_kernel_rfl
private theorem slice5328 : computed 5328 5584 = 834081804168377 := by fourth_kernel_rfl
private theorem slice5584 : computed 5584 5840 = 724637944615307 := by fourth_kernel_rfl
private theorem slice5840 : computed 5840 6096 = 696347232605208 := by fourth_kernel_rfl
private theorem slice6096 : computed 6096 6352 = 714250930983189 := by fourth_kernel_rfl
private theorem slice6352 : computed 6352 6608 = 623172475694315 := by fourth_kernel_rfl
private theorem slice6608 : computed 6608 6864 = 622177784108451 := by fourth_kernel_rfl
private theorem slice6864 : computed 6864 7120 = 581651859833248 := by fourth_kernel_rfl
private theorem slice7120 : computed 7120 7376 = 542350409531385 := by fourth_kernel_rfl
private theorem slice7376 : computed 7376 7632 = 582331561819832 := by fourth_kernel_rfl
private theorem slice7632 : computed 7632 7888 = 546288770239091 := by fourth_kernel_rfl
private theorem slice7888 : computed 7888 8144 = 457741389847233 := by fourth_kernel_rfl
private theorem slice8144 : computed 8144 8400 = 515733696712159 := by fourth_kernel_rfl
private theorem slice8400 : computed 8400 8656 = 448816825760602 := by fourth_kernel_rfl
private theorem slice8656 : computed 8656 8912 = 522330816521925 := by fourth_kernel_rfl
private theorem slice8912 : computed 8912 9168 = 458267631386999 := by fourth_kernel_rfl
private theorem slice9168 : computed 9168 9424 = 478484676675445 := by fourth_kernel_rfl

theorem span00 : computed 1232 9424 = 33928409295499843 := by
  have running0 := slice1232
  have running1 : computed 1232 1744 = 6001281980883227 :=
    add (b := 1488) (by decide) (by decide) running0 slice1488 (by decide)
  have running2 : computed 1232 2000 = 8236819930907173 :=
    add (b := 1744) (by decide) (by decide) running1 slice1744 (by decide)
  have running3 : computed 1232 2256 = 10230626360369927 :=
    add (b := 2000) (by decide) (by decide) running2 slice2000 (by decide)
  have running4 : computed 1232 2512 = 12084911790287677 :=
    add (b := 2256) (by decide) (by decide) running3 slice2256 (by decide)
  have running5 : computed 1232 2768 = 13860077428861177 :=
    add (b := 2512) (by decide) (by decide) running4 slice2512 (by decide)
  have running6 : computed 1232 3024 = 15308856500614897 :=
    add (b := 2768) (by decide) (by decide) running5 slice2768 (by decide)
  have running7 : computed 1232 3280 = 16517537498277423 :=
    add (b := 3024) (by decide) (by decide) running6 slice3024 (by decide)
  have running8 : computed 1232 3536 = 17804662598531295 :=
    add (b := 3280) (by decide) (by decide) running7 slice3280 (by decide)
  have running9 : computed 1232 3792 = 19012123253247649 :=
    add (b := 3536) (by decide) (by decide) running8 slice3536 (by decide)
  have running10 : computed 1232 4048 = 20109517643676153 :=
    add (b := 3792) (by decide) (by decide) running9 slice3792 (by decide)
  have running11 : computed 1232 4304 = 21209905165219469 :=
    add (b := 4048) (by decide) (by decide) running10 slice4048 (by decide)
  have running12 : computed 1232 4560 = 22060277199840608 :=
    add (b := 4304) (by decide) (by decide) running11 slice4304 (by decide)
  have running13 : computed 1232 4816 = 22988986802851170 :=
    add (b := 4560) (by decide) (by decide) running12 slice4560 (by decide)
  have running14 : computed 1232 5072 = 23815224518453249 :=
    add (b := 4816) (by decide) (by decide) running13 slice4816 (by decide)
  have running15 : computed 1232 5328 = 24579743484997077 :=
    add (b := 5072) (by decide) (by decide) running14 slice5072 (by decide)
  have running16 : computed 1232 5584 = 25413825289165454 :=
    add (b := 5328) (by decide) (by decide) running15 slice5328 (by decide)
  have running17 : computed 1232 5840 = 26138463233780761 :=
    add (b := 5584) (by decide) (by decide) running16 slice5584 (by decide)
  have running18 : computed 1232 6096 = 26834810466385969 :=
    add (b := 5840) (by decide) (by decide) running17 slice5840 (by decide)
  have running19 : computed 1232 6352 = 27549061397369158 :=
    add (b := 6096) (by decide) (by decide) running18 slice6096 (by decide)
  have running20 : computed 1232 6608 = 28172233873063473 :=
    add (b := 6352) (by decide) (by decide) running19 slice6352 (by decide)
  have running21 : computed 1232 6864 = 28794411657171924 :=
    add (b := 6608) (by decide) (by decide) running20 slice6608 (by decide)
  have running22 : computed 1232 7120 = 29376063517005172 :=
    add (b := 6864) (by decide) (by decide) running21 slice6864 (by decide)
  have running23 : computed 1232 7376 = 29918413926536557 :=
    add (b := 7120) (by decide) (by decide) running22 slice7120 (by decide)
  have running24 : computed 1232 7632 = 30500745488356389 :=
    add (b := 7376) (by decide) (by decide) running23 slice7376 (by decide)
  have running25 : computed 1232 7888 = 31047034258595480 :=
    add (b := 7632) (by decide) (by decide) running24 slice7632 (by decide)
  have running26 : computed 1232 8144 = 31504775648442713 :=
    add (b := 7888) (by decide) (by decide) running25 slice7888 (by decide)
  have running27 : computed 1232 8400 = 32020509345154872 :=
    add (b := 8144) (by decide) (by decide) running26 slice8144 (by decide)
  have running28 : computed 1232 8656 = 32469326170915474 :=
    add (b := 8400) (by decide) (by decide) running27 slice8400 (by decide)
  have running29 : computed 1232 8912 = 32991656987437399 :=
    add (b := 8656) (by decide) (by decide) running28 slice8656 (by decide)
  have running30 : computed 1232 9168 = 33449924618824398 :=
    add (b := 8912) (by decide) (by decide) running29 slice8912 (by decide)
  have running31 : computed 1232 9424 = 33928409295499843 :=
    add (b := 9168) (by decide) (by decide) running30 slice9168 (by decide)
  exact running31

end OMA.S_mo_212985.FifthSemiprime


set_option maxRecDepth 160000
set_option maxHeartbeats 0

namespace OMA.S_mo_212985.FifthSemiprime

private theorem slice9424 : computed 9424 9680 = 451504044495903 := by fourth_kernel_rfl
private theorem slice9680 : computed 9680 9936 = 455243618289254 := by fourth_kernel_rfl
private theorem slice9936 : computed 9936 10192 = 384632934090113 := by fourth_kernel_rfl
private theorem slice10192 : computed 10192 10448 = 376435909859419 := by fourth_kernel_rfl
private theorem slice10448 : computed 10448 10704 = 381622825889685 := by fourth_kernel_rfl
private theorem slice10704 : computed 10704 10960 = 373183410066633 := by fourth_kernel_rfl
private theorem slice10960 : computed 10960 11216 = 351405142271882 := by fourth_kernel_rfl
private theorem slice11216 : computed 11216 11472 = 344476373638444 := by fourth_kernel_rfl
private theorem slice11472 : computed 11472 11728 = 311613467921164 := by fourth_kernel_rfl
private theorem slice11728 : computed 11728 11984 = 381620590285707 := by fourth_kernel_rfl
private theorem slice11984 : computed 11984 12240 = 312068079806561 := by fourth_kernel_rfl
private theorem slice12240 : computed 12240 12496 = 354750316001273 := by fourth_kernel_rfl
private theorem slice12496 : computed 12496 12752 = 359666053961608 := by fourth_kernel_rfl
private theorem slice12752 : computed 12752 13008 = 340593374178541 := by fourth_kernel_rfl
private theorem slice13008 : computed 13008 13264 = 300320345127288 := by fourth_kernel_rfl
private theorem slice13264 : computed 13264 13520 = 283374961317479 := by fourth_kernel_rfl
private theorem slice13520 : computed 13520 13776 = 311345786724016 := by fourth_kernel_rfl
private theorem slice13776 : computed 13776 14032 = 284083228523268 := by fourth_kernel_rfl
private theorem slice14032 : computed 14032 14288 = 225575999761029 := by fourth_kernel_rfl
private theorem slice14288 : computed 14288 14544 = 284965750560157 := by fourth_kernel_rfl
private theorem slice14544 : computed 14544 14800 = 321339607171983 := by fourth_kernel_rfl
private theorem slice14800 : computed 14800 15056 = 244981012965934 := by fourth_kernel_rfl
private theorem slice15056 : computed 15056 15312 = 300806862144252 := by fourth_kernel_rfl
private theorem slice15312 : computed 15312 15568 = 266313554200126 := by fourth_kernel_rfl
private theorem slice15568 : computed 15568 15824 = 310007099730448 := by fourth_kernel_rfl
private theorem slice15824 : computed 15824 16080 = 228680921441059 := by fourth_kernel_rfl
private theorem slice16080 : computed 16080 16336 = 216004199271541 := by fourth_kernel_rfl
private theorem slice16336 : computed 16336 16592 = 231235017322025 := by fourth_kernel_rfl
private theorem slice16592 : computed 16592 16848 = 227624150598482 := by fourth_kernel_rfl
private theorem slice16848 : computed 16848 17104 = 242065978664561 := by fourth_kernel_rfl
private theorem slice17104 : computed 17104 17360 = 220568028236658 := by fourth_kernel_rfl
private theorem slice17360 : computed 17360 17616 = 252358223575978 := by fourth_kernel_rfl

theorem span01 : computed 9424 17616 = 9930466868092471 := by
  have running0 := slice9424
  have running1 : computed 9424 9936 = 906747662785157 :=
    add (b := 9680) (by decide) (by decide) running0 slice9680 (by decide)
  have running2 : computed 9424 10192 = 1291380596875270 :=
    add (b := 9936) (by decide) (by decide) running1 slice9936 (by decide)
  have running3 : computed 9424 10448 = 1667816506734689 :=
    add (b := 10192) (by decide) (by decide) running2 slice10192 (by decide)
  have running4 : computed 9424 10704 = 2049439332624374 :=
    add (b := 10448) (by decide) (by decide) running3 slice10448 (by decide)
  have running5 : computed 9424 10960 = 2422622742691007 :=
    add (b := 10704) (by decide) (by decide) running4 slice10704 (by decide)
  have running6 : computed 9424 11216 = 2774027884962889 :=
    add (b := 10960) (by decide) (by decide) running5 slice10960 (by decide)
  have running7 : computed 9424 11472 = 3118504258601333 :=
    add (b := 11216) (by decide) (by decide) running6 slice11216 (by decide)
  have running8 : computed 9424 11728 = 3430117726522497 :=
    add (b := 11472) (by decide) (by decide) running7 slice11472 (by decide)
  have running9 : computed 9424 11984 = 3811738316808204 :=
    add (b := 11728) (by decide) (by decide) running8 slice11728 (by decide)
  have running10 : computed 9424 12240 = 4123806396614765 :=
    add (b := 11984) (by decide) (by decide) running9 slice11984 (by decide)
  have running11 : computed 9424 12496 = 4478556712616038 :=
    add (b := 12240) (by decide) (by decide) running10 slice12240 (by decide)
  have running12 : computed 9424 12752 = 4838222766577646 :=
    add (b := 12496) (by decide) (by decide) running11 slice12496 (by decide)
  have running13 : computed 9424 13008 = 5178816140756187 :=
    add (b := 12752) (by decide) (by decide) running12 slice12752 (by decide)
  have running14 : computed 9424 13264 = 5479136485883475 :=
    add (b := 13008) (by decide) (by decide) running13 slice13008 (by decide)
  have running15 : computed 9424 13520 = 5762511447200954 :=
    add (b := 13264) (by decide) (by decide) running14 slice13264 (by decide)
  have running16 : computed 9424 13776 = 6073857233924970 :=
    add (b := 13520) (by decide) (by decide) running15 slice13520 (by decide)
  have running17 : computed 9424 14032 = 6357940462448238 :=
    add (b := 13776) (by decide) (by decide) running16 slice13776 (by decide)
  have running18 : computed 9424 14288 = 6583516462209267 :=
    add (b := 14032) (by decide) (by decide) running17 slice14032 (by decide)
  have running19 : computed 9424 14544 = 6868482212769424 :=
    add (b := 14288) (by decide) (by decide) running18 slice14288 (by decide)
  have running20 : computed 9424 14800 = 7189821819941407 :=
    add (b := 14544) (by decide) (by decide) running19 slice14544 (by decide)
  have running21 : computed 9424 15056 = 7434802832907341 :=
    add (b := 14800) (by decide) (by decide) running20 slice14800 (by decide)
  have running22 : computed 9424 15312 = 7735609695051593 :=
    add (b := 15056) (by decide) (by decide) running21 slice15056 (by decide)
  have running23 : computed 9424 15568 = 8001923249251719 :=
    add (b := 15312) (by decide) (by decide) running22 slice15312 (by decide)
  have running24 : computed 9424 15824 = 8311930348982167 :=
    add (b := 15568) (by decide) (by decide) running23 slice15568 (by decide)
  have running25 : computed 9424 16080 = 8540611270423226 :=
    add (b := 15824) (by decide) (by decide) running24 slice15824 (by decide)
  have running26 : computed 9424 16336 = 8756615469694767 :=
    add (b := 16080) (by decide) (by decide) running25 slice16080 (by decide)
  have running27 : computed 9424 16592 = 8987850487016792 :=
    add (b := 16336) (by decide) (by decide) running26 slice16336 (by decide)
  have running28 : computed 9424 16848 = 9215474637615274 :=
    add (b := 16592) (by decide) (by decide) running27 slice16592 (by decide)
  have running29 : computed 9424 17104 = 9457540616279835 :=
    add (b := 16848) (by decide) (by decide) running28 slice16848 (by decide)
  have running30 : computed 9424 17360 = 9678108644516493 :=
    add (b := 17104) (by decide) (by decide) running29 slice17104 (by decide)
  have running31 : computed 9424 17616 = 9930466868092471 :=
    add (b := 17360) (by decide) (by decide) running30 slice17360 (by decide)
  exact running31

end OMA.S_mo_212985.FifthSemiprime


set_option maxRecDepth 160000
set_option maxHeartbeats 0

namespace OMA.S_mo_212985.FifthSemiprime

private theorem slice17616 : computed 17616 17872 = 197070721649666 := by fourth_kernel_rfl
private theorem slice17872 : computed 17872 18128 = 244818636273233 := by fourth_kernel_rfl
private theorem slice18128 : computed 18128 18384 = 241529025067414 := by fourth_kernel_rfl
private theorem slice18384 : computed 18384 18640 = 196748247504929 := by fourth_kernel_rfl
private theorem slice18640 : computed 18640 18896 = 153643342958077 := by fourth_kernel_rfl
private theorem slice18896 : computed 18896 19152 = 183209650927842 := by fourth_kernel_rfl
private theorem slice19152 : computed 19152 19408 = 196509759090467 := by fourth_kernel_rfl
private theorem slice19408 : computed 19408 19664 = 225059561065397 := by fourth_kernel_rfl
private theorem slice19664 : computed 19664 19920 = 198286224244103 := by fourth_kernel_rfl
private theorem slice19920 : computed 19920 20176 = 225490125101222 := by fourth_kernel_rfl
private theorem slice20176 : computed 20176 20432 = 192208550491464 := by fourth_kernel_rfl
private theorem slice20432 : computed 20432 20688 = 153232118373054 := by fourth_kernel_rfl
private theorem slice20688 : computed 20688 20944 = 186875149925892 := by fourth_kernel_rfl
private theorem slice20944 : computed 20944 21200 = 205225311526932 := by fourth_kernel_rfl
private theorem slice21200 : computed 21200 21456 = 153689174147460 := by fourth_kernel_rfl
private theorem slice21456 : computed 21456 21712 = 199932431178117 := by fourth_kernel_rfl
private theorem slice21712 : computed 21712 21968 = 176715648798333 := by fourth_kernel_rfl
private theorem slice21968 : computed 21968 22224 = 187677925165296 := by fourth_kernel_rfl
private theorem slice22224 : computed 22224 22480 = 158673436468371 := by fourth_kernel_rfl
private theorem slice22480 : computed 22480 22736 = 175993754014252 := by fourth_kernel_rfl
private theorem slice22736 : computed 22736 22992 = 147809367594089 := by fourth_kernel_rfl
private theorem slice22992 : computed 22992 23248 = 183600966270980 := by fourth_kernel_rfl
private theorem slice23248 : computed 23248 23504 = 130922948952459 := by fourth_kernel_rfl
private theorem slice23504 : computed 23504 23760 = 178076421686467 := by fourth_kernel_rfl
private theorem slice23760 : computed 23760 24016 = 169654229330379 := by fourth_kernel_rfl
private theorem slice24016 : computed 24016 24272 = 172983465984325 := by fourth_kernel_rfl
private theorem slice24272 : computed 24272 24528 = 129179103184169 := by fourth_kernel_rfl
private theorem slice24528 : computed 24528 24784 = 115901194875697 := by fourth_kernel_rfl
private theorem slice24784 : computed 24784 25040 = 142727123268536 := by fourth_kernel_rfl
private theorem slice25040 : computed 25040 25296 = 123730441118633 := by fourth_kernel_rfl
private theorem slice25296 : computed 25296 25552 = 138716867132283 := by fourth_kernel_rfl
private theorem slice25552 : computed 25552 25808 = 153000467099879 := by fourth_kernel_rfl

theorem span02 : computed 17616 25808 = 5638891390469417 := by
  have running0 := slice17616
  have running1 : computed 17616 18128 = 441889357922899 :=
    add (b := 17872) (by decide) (by decide) running0 slice17872 (by decide)
  have running2 : computed 17616 18384 = 683418382990313 :=
    add (b := 18128) (by decide) (by decide) running1 slice18128 (by decide)
  have running3 : computed 17616 18640 = 880166630495242 :=
    add (b := 18384) (by decide) (by decide) running2 slice18384 (by decide)
  have running4 : computed 17616 18896 = 1033809973453319 :=
    add (b := 18640) (by decide) (by decide) running3 slice18640 (by decide)
  have running5 : computed 17616 19152 = 1217019624381161 :=
    add (b := 18896) (by decide) (by decide) running4 slice18896 (by decide)
  have running6 : computed 17616 19408 = 1413529383471628 :=
    add (b := 19152) (by decide) (by decide) running5 slice19152 (by decide)
  have running7 : computed 17616 19664 = 1638588944537025 :=
    add (b := 19408) (by decide) (by decide) running6 slice19408 (by decide)
  have running8 : computed 17616 19920 = 1836875168781128 :=
    add (b := 19664) (by decide) (by decide) running7 slice19664 (by decide)
  have running9 : computed 17616 20176 = 2062365293882350 :=
    add (b := 19920) (by decide) (by decide) running8 slice19920 (by decide)
  have running10 : computed 17616 20432 = 2254573844373814 :=
    add (b := 20176) (by decide) (by decide) running9 slice20176 (by decide)
  have running11 : computed 17616 20688 = 2407805962746868 :=
    add (b := 20432) (by decide) (by decide) running10 slice20432 (by decide)
  have running12 : computed 17616 20944 = 2594681112672760 :=
    add (b := 20688) (by decide) (by decide) running11 slice20688 (by decide)
  have running13 : computed 17616 21200 = 2799906424199692 :=
    add (b := 20944) (by decide) (by decide) running12 slice20944 (by decide)
  have running14 : computed 17616 21456 = 2953595598347152 :=
    add (b := 21200) (by decide) (by decide) running13 slice21200 (by decide)
  have running15 : computed 17616 21712 = 3153528029525269 :=
    add (b := 21456) (by decide) (by decide) running14 slice21456 (by decide)
  have running16 : computed 17616 21968 = 3330243678323602 :=
    add (b := 21712) (by decide) (by decide) running15 slice21712 (by decide)
  have running17 : computed 17616 22224 = 3517921603488898 :=
    add (b := 21968) (by decide) (by decide) running16 slice21968 (by decide)
  have running18 : computed 17616 22480 = 3676595039957269 :=
    add (b := 22224) (by decide) (by decide) running17 slice22224 (by decide)
  have running19 : computed 17616 22736 = 3852588793971521 :=
    add (b := 22480) (by decide) (by decide) running18 slice22480 (by decide)
  have running20 : computed 17616 22992 = 4000398161565610 :=
    add (b := 22736) (by decide) (by decide) running19 slice22736 (by decide)
  have running21 : computed 17616 23248 = 4183999127836590 :=
    add (b := 22992) (by decide) (by decide) running20 slice22992 (by decide)
  have running22 : computed 17616 23504 = 4314922076789049 :=
    add (b := 23248) (by decide) (by decide) running21 slice23248 (by decide)
  have running23 : computed 17616 23760 = 4492998498475516 :=
    add (b := 23504) (by decide) (by decide) running22 slice23504 (by decide)
  have running24 : computed 17616 24016 = 4662652727805895 :=
    add (b := 23760) (by decide) (by decide) running23 slice23760 (by decide)
  have running25 : computed 17616 24272 = 4835636193790220 :=
    add (b := 24016) (by decide) (by decide) running24 slice24016 (by decide)
  have running26 : computed 17616 24528 = 4964815296974389 :=
    add (b := 24272) (by decide) (by decide) running25 slice24272 (by decide)
  have running27 : computed 17616 24784 = 5080716491850086 :=
    add (b := 24528) (by decide) (by decide) running26 slice24528 (by decide)
  have running28 : computed 17616 25040 = 5223443615118622 :=
    add (b := 24784) (by decide) (by decide) running27 slice24784 (by decide)
  have running29 : computed 17616 25296 = 5347174056237255 :=
    add (b := 25040) (by decide) (by decide) running28 slice25040 (by decide)
  have running30 : computed 17616 25552 = 5485890923369538 :=
    add (b := 25296) (by decide) (by decide) running29 slice25296 (by decide)
  have running31 : computed 17616 25808 = 5638891390469417 :=
    add (b := 25552) (by decide) (by decide) running30 slice25552 (by decide)
  exact running31

end OMA.S_mo_212985.FifthSemiprime


set_option maxRecDepth 160000
set_option maxHeartbeats 0

namespace OMA.S_mo_212985.FifthSemiprime

private theorem slice25808 : computed 25808 26064 = 134415332638303 := by fourth_kernel_rfl
private theorem slice26064 : computed 26064 26320 = 137447781048009 := by fourth_kernel_rfl
private theorem slice26320 : computed 26320 26576 = 124847990409275 := by fourth_kernel_rfl
private theorem slice26576 : computed 26576 26832 = 132978030115585 := by fourth_kernel_rfl
private theorem slice26832 : computed 26832 27088 = 141307344622181 := by fourth_kernel_rfl
private theorem slice27088 : computed 27088 27344 = 104346151330902 := by fourth_kernel_rfl
private theorem slice27344 : computed 27344 27600 = 102937382622648 := by fourth_kernel_rfl
private theorem slice27600 : computed 27600 27856 = 144329851971889 := by fourth_kernel_rfl
private theorem slice27856 : computed 27856 28112 = 122863992160913 := by fourth_kernel_rfl
private theorem slice28112 : computed 28112 28368 = 88525420261269 := by fourth_kernel_rfl
private theorem slice28368 : computed 28368 28624 = 132701556338407 := by fourth_kernel_rfl
private theorem slice28624 : computed 28624 28880 = 130378957702675 := by fourth_kernel_rfl
private theorem slice28880 : computed 28880 29136 = 92925552026376 := by fourth_kernel_rfl
private theorem slice29136 : computed 29136 29392 = 117640638099041 := by fourth_kernel_rfl
private theorem slice29392 : computed 29392 29648 = 102427630377608 := by fourth_kernel_rfl
private theorem slice29648 : computed 29648 29904 = 88115039183939 := by fourth_kernel_rfl
private theorem slice29904 : computed 29904 30160 = 94903328069359 := by fourth_kernel_rfl
private theorem slice30160 : computed 30160 30416 = 97367561472553 := by fourth_kernel_rfl
private theorem slice30416 : computed 30416 30672 = 91577144996351 := by fourth_kernel_rfl
private theorem slice30672 : computed 30672 30928 = 97773670757167 := by fourth_kernel_rfl
private theorem slice30928 : computed 30928 31184 = 103597187733800 := by fourth_kernel_rfl
private theorem slice31184 : computed 31184 31440 = 94265595592769 := by fourth_kernel_rfl
private theorem slice31440 : computed 31440 31696 = 84686097850266 := by fourth_kernel_rfl
private theorem slice31696 : computed 31696 31952 = 68705998883853 := by fourth_kernel_rfl
private theorem slice31952 : computed 31952 32208 = 99006249425657 := by fourth_kernel_rfl
private theorem slice32208 : computed 32208 32464 = 96636784732886 := by fourth_kernel_rfl
private theorem slice32464 : computed 32464 32720 = 94495083828966 := by fourth_kernel_rfl
private theorem slice32720 : computed 32720 32976 = 75551917594155 := by fourth_kernel_rfl
private theorem slice32976 : computed 32976 33232 = 86557969893615 := by fourth_kernel_rfl
private theorem slice33232 : computed 33232 33488 = 75000343291001 := by fourth_kernel_rfl
private theorem slice33488 : computed 33488 33744 = 82184969277497 := by fourth_kernel_rfl
private theorem slice33744 : computed 33744 34000 = 77277752004672 := by fourth_kernel_rfl

theorem span03 : computed 25808 34000 = 3317776306313587 := by
  have running0 := slice25808
  have running1 : computed 25808 26320 = 271863113686312 :=
    add (b := 26064) (by decide) (by decide) running0 slice26064 (by decide)
  have running2 : computed 25808 26576 = 396711104095587 :=
    add (b := 26320) (by decide) (by decide) running1 slice26320 (by decide)
  have running3 : computed 25808 26832 = 529689134211172 :=
    add (b := 26576) (by decide) (by decide) running2 slice26576 (by decide)
  have running4 : computed 25808 27088 = 670996478833353 :=
    add (b := 26832) (by decide) (by decide) running3 slice26832 (by decide)
  have running5 : computed 25808 27344 = 775342630164255 :=
    add (b := 27088) (by decide) (by decide) running4 slice27088 (by decide)
  have running6 : computed 25808 27600 = 878280012786903 :=
    add (b := 27344) (by decide) (by decide) running5 slice27344 (by decide)
  have running7 : computed 25808 27856 = 1022609864758792 :=
    add (b := 27600) (by decide) (by decide) running6 slice27600 (by decide)
  have running8 : computed 25808 28112 = 1145473856919705 :=
    add (b := 27856) (by decide) (by decide) running7 slice27856 (by decide)
  have running9 : computed 25808 28368 = 1233999277180974 :=
    add (b := 28112) (by decide) (by decide) running8 slice28112 (by decide)
  have running10 : computed 25808 28624 = 1366700833519381 :=
    add (b := 28368) (by decide) (by decide) running9 slice28368 (by decide)
  have running11 : computed 25808 28880 = 1497079791222056 :=
    add (b := 28624) (by decide) (by decide) running10 slice28624 (by decide)
  have running12 : computed 25808 29136 = 1590005343248432 :=
    add (b := 28880) (by decide) (by decide) running11 slice28880 (by decide)
  have running13 : computed 25808 29392 = 1707645981347473 :=
    add (b := 29136) (by decide) (by decide) running12 slice29136 (by decide)
  have running14 : computed 25808 29648 = 1810073611725081 :=
    add (b := 29392) (by decide) (by decide) running13 slice29392 (by decide)
  have running15 : computed 25808 29904 = 1898188650909020 :=
    add (b := 29648) (by decide) (by decide) running14 slice29648 (by decide)
  have running16 : computed 25808 30160 = 1993091978978379 :=
    add (b := 29904) (by decide) (by decide) running15 slice29904 (by decide)
  have running17 : computed 25808 30416 = 2090459540450932 :=
    add (b := 30160) (by decide) (by decide) running16 slice30160 (by decide)
  have running18 : computed 25808 30672 = 2182036685447283 :=
    add (b := 30416) (by decide) (by decide) running17 slice30416 (by decide)
  have running19 : computed 25808 30928 = 2279810356204450 :=
    add (b := 30672) (by decide) (by decide) running18 slice30672 (by decide)
  have running20 : computed 25808 31184 = 2383407543938250 :=
    add (b := 30928) (by decide) (by decide) running19 slice30928 (by decide)
  have running21 : computed 25808 31440 = 2477673139531019 :=
    add (b := 31184) (by decide) (by decide) running20 slice31184 (by decide)
  have running22 : computed 25808 31696 = 2562359237381285 :=
    add (b := 31440) (by decide) (by decide) running21 slice31440 (by decide)
  have running23 : computed 25808 31952 = 2631065236265138 :=
    add (b := 31696) (by decide) (by decide) running22 slice31696 (by decide)
  have running24 : computed 25808 32208 = 2730071485690795 :=
    add (b := 31952) (by decide) (by decide) running23 slice31952 (by decide)
  have running25 : computed 25808 32464 = 2826708270423681 :=
    add (b := 32208) (by decide) (by decide) running24 slice32208 (by decide)
  have running26 : computed 25808 32720 = 2921203354252647 :=
    add (b := 32464) (by decide) (by decide) running25 slice32464 (by decide)
  have running27 : computed 25808 32976 = 2996755271846802 :=
    add (b := 32720) (by decide) (by decide) running26 slice32720 (by decide)
  have running28 : computed 25808 33232 = 3083313241740417 :=
    add (b := 32976) (by decide) (by decide) running27 slice32976 (by decide)
  have running29 : computed 25808 33488 = 3158313585031418 :=
    add (b := 33232) (by decide) (by decide) running28 slice33232 (by decide)
  have running30 : computed 25808 33744 = 3240498554308915 :=
    add (b := 33488) (by decide) (by decide) running29 slice33488 (by decide)
  have running31 : computed 25808 34000 = 3317776306313587 :=
    add (b := 33744) (by decide) (by decide) running30 slice33744 (by decide)
  exact running31

end OMA.S_mo_212985.FifthSemiprime


set_option maxRecDepth 160000
set_option maxHeartbeats 0

namespace OMA.S_mo_212985.FifthSemiprime

private theorem slice34000 : computed 34000 34256 = 57934161325132 := by fourth_kernel_rfl
private theorem slice34256 : computed 34256 34512 = 81670496347451 := by fourth_kernel_rfl
private theorem slice34512 : computed 34512 34768 = 73886475639309 := by fourth_kernel_rfl
private theorem slice34768 : computed 34768 35024 = 50559420337504 := by fourth_kernel_rfl
private theorem slice35024 : computed 35024 35280 = 64747596398369 := by fourth_kernel_rfl
private theorem slice35280 : computed 35280 35536 = 65140224382546 := by fourth_kernel_rfl
private theorem slice35536 : computed 35536 35792 = 41458199204555 := by fourth_kernel_rfl
private theorem slice35792 : computed 35792 36048 = 66182965789401 := by fourth_kernel_rfl
private theorem slice36048 : computed 36048 36304 = 52434409385637 := by fourth_kernel_rfl
private theorem slice36304 : computed 36304 36560 = 52626776017383 := by fourth_kernel_rfl
private theorem slice36560 : computed 36560 36816 = 59250222885317 := by fourth_kernel_rfl
private theorem slice36816 : computed 36816 37072 = 55110355059732 := by fourth_kernel_rfl
private theorem slice37072 : computed 37072 37328 = 41184992370328 := by fourth_kernel_rfl
private theorem slice37328 : computed 37328 37584 = 54384456701301 := by fourth_kernel_rfl
private theorem slice37584 : computed 37584 37840 = 35963581103960 := by fourth_kernel_rfl
private theorem slice37840 : computed 37840 38096 = 37815988680150 := by fourth_kernel_rfl
private theorem slice38096 : computed 38096 38352 = 42438612380067 := by fourth_kernel_rfl
private theorem slice38352 : computed 38352 38608 = 26406349088241 := by fourth_kernel_rfl
private theorem slice38608 : computed 38608 38864 = 41441968518130 := by fourth_kernel_rfl
private theorem slice38864 : computed 38864 39120 = 34898853538512 := by fourth_kernel_rfl
private theorem slice39120 : computed 39120 39376 = 35286812201038 := by fourth_kernel_rfl
private theorem slice39376 : computed 39376 39632 = 26875859062962 := by fourth_kernel_rfl
private theorem slice39632 : computed 39632 39888 = 30820903932072 := by fourth_kernel_rfl
private theorem slice39888 : computed 39888 40144 = 22259444093246 := by fourth_kernel_rfl
private theorem slice40144 : computed 40144 40400 = 19756236807718 := by fourth_kernel_rfl
private theorem slice40400 : computed 40400 40656 = 21724807563925 := by fourth_kernel_rfl
private theorem slice40656 : computed 40656 40912 = 19735701017982 := by fourth_kernel_rfl
private theorem slice40912 : computed 40912 41168 = 17095804735873 := by fourth_kernel_rfl
private theorem slice41168 : computed 41168 41424 = 17819709090582 := by fourth_kernel_rfl
private theorem slice41424 : computed 41424 41680 = 14826589894691 := by fourth_kernel_rfl
private theorem slice41680 : computed 41680 41936 = 11080549849130 := by fourth_kernel_rfl
private theorem slice41936 : computed 41936 42192 = 10701790518115 := by fourth_kernel_rfl

theorem span04 : computed 34000 42192 = 1283520313920359 := by
  have running0 := slice34000
  have running1 : computed 34000 34512 = 139604657672583 :=
    add (b := 34256) (by decide) (by decide) running0 slice34256 (by decide)
  have running2 : computed 34000 34768 = 213491133311892 :=
    add (b := 34512) (by decide) (by decide) running1 slice34512 (by decide)
  have running3 : computed 34000 35024 = 264050553649396 :=
    add (b := 34768) (by decide) (by decide) running2 slice34768 (by decide)
  have running4 : computed 34000 35280 = 328798150047765 :=
    add (b := 35024) (by decide) (by decide) running3 slice35024 (by decide)
  have running5 : computed 34000 35536 = 393938374430311 :=
    add (b := 35280) (by decide) (by decide) running4 slice35280 (by decide)
  have running6 : computed 34000 35792 = 435396573634866 :=
    add (b := 35536) (by decide) (by decide) running5 slice35536 (by decide)
  have running7 : computed 34000 36048 = 501579539424267 :=
    add (b := 35792) (by decide) (by decide) running6 slice35792 (by decide)
  have running8 : computed 34000 36304 = 554013948809904 :=
    add (b := 36048) (by decide) (by decide) running7 slice36048 (by decide)
  have running9 : computed 34000 36560 = 606640724827287 :=
    add (b := 36304) (by decide) (by decide) running8 slice36304 (by decide)
  have running10 : computed 34000 36816 = 665890947712604 :=
    add (b := 36560) (by decide) (by decide) running9 slice36560 (by decide)
  have running11 : computed 34000 37072 = 721001302772336 :=
    add (b := 36816) (by decide) (by decide) running10 slice36816 (by decide)
  have running12 : computed 34000 37328 = 762186295142664 :=
    add (b := 37072) (by decide) (by decide) running11 slice37072 (by decide)
  have running13 : computed 34000 37584 = 816570751843965 :=
    add (b := 37328) (by decide) (by decide) running12 slice37328 (by decide)
  have running14 : computed 34000 37840 = 852534332947925 :=
    add (b := 37584) (by decide) (by decide) running13 slice37584 (by decide)
  have running15 : computed 34000 38096 = 890350321628075 :=
    add (b := 37840) (by decide) (by decide) running14 slice37840 (by decide)
  have running16 : computed 34000 38352 = 932788934008142 :=
    add (b := 38096) (by decide) (by decide) running15 slice38096 (by decide)
  have running17 : computed 34000 38608 = 959195283096383 :=
    add (b := 38352) (by decide) (by decide) running16 slice38352 (by decide)
  have running18 : computed 34000 38864 = 1000637251614513 :=
    add (b := 38608) (by decide) (by decide) running17 slice38608 (by decide)
  have running19 : computed 34000 39120 = 1035536105153025 :=
    add (b := 38864) (by decide) (by decide) running18 slice38864 (by decide)
  have running20 : computed 34000 39376 = 1070822917354063 :=
    add (b := 39120) (by decide) (by decide) running19 slice39120 (by decide)
  have running21 : computed 34000 39632 = 1097698776417025 :=
    add (b := 39376) (by decide) (by decide) running20 slice39376 (by decide)
  have running22 : computed 34000 39888 = 1128519680349097 :=
    add (b := 39632) (by decide) (by decide) running21 slice39632 (by decide)
  have running23 : computed 34000 40144 = 1150779124442343 :=
    add (b := 39888) (by decide) (by decide) running22 slice39888 (by decide)
  have running24 : computed 34000 40400 = 1170535361250061 :=
    add (b := 40144) (by decide) (by decide) running23 slice40144 (by decide)
  have running25 : computed 34000 40656 = 1192260168813986 :=
    add (b := 40400) (by decide) (by decide) running24 slice40400 (by decide)
  have running26 : computed 34000 40912 = 1211995869831968 :=
    add (b := 40656) (by decide) (by decide) running25 slice40656 (by decide)
  have running27 : computed 34000 41168 = 1229091674567841 :=
    add (b := 40912) (by decide) (by decide) running26 slice40912 (by decide)
  have running28 : computed 34000 41424 = 1246911383658423 :=
    add (b := 41168) (by decide) (by decide) running27 slice41168 (by decide)
  have running29 : computed 34000 41680 = 1261737973553114 :=
    add (b := 41424) (by decide) (by decide) running28 slice41424 (by decide)
  have running30 : computed 34000 41936 = 1272818523402244 :=
    add (b := 41680) (by decide) (by decide) running29 slice41680 (by decide)
  have running31 : computed 34000 42192 = 1283520313920359 :=
    add (b := 41936) (by decide) (by decide) running30 slice41936 (by decide)
  exact running31

end OMA.S_mo_212985.FifthSemiprime


set_option maxRecDepth 160000
set_option maxHeartbeats 0

namespace OMA.S_mo_212985.FifthSemiprime

private theorem slice42192 : computed 42192 42448 = 8436976360182 := by fourth_kernel_rfl
private theorem slice42448 : computed 42448 42704 = 5527528352604 := by fourth_kernel_rfl
private theorem slice42704 : computed 42704 42960 = 2896935754655 := by fourth_kernel_rfl
private theorem slice42960 : computed 42960 43197 = 760070998031 := by fourth_kernel_rfl

theorem span05 : computed 42192 43197 = 17621511465472 := by
  have running0 := slice42192
  have running1 : computed 42192 42704 = 13964504712786 :=
    add (b := 42448) (by decide) (by decide) running0 slice42448 (by decide)
  have running2 : computed 42192 42960 = 16861440467441 :=
    add (b := 42704) (by decide) (by decide) running1 slice42704 (by decide)
  have running3 : computed 42192 43197 = 17621511465472 :=
    add (b := 42960) (by decide) (by decide) running2 slice42960 (by decide)
  exact running3

end OMA.S_mo_212985.FifthSemiprime
