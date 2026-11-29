import PassosNumericosDoQuarto
import FastRoughWheel

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace OMA.S_mo_212985.FourthSpecialized

open RoughRecursion

private theorem leaf73 : q72 fastWheel 3453313 = 554417640572 := by rough_kernel_refl
private theorem leaf74 : q73 fastWheel 3383725 = 530357708315 := by rough_kernel_refl
private theorem leaf75 : q74 fastWheel 3349972 = 518166815044 := by rough_kernel_refl
private theorem leaf76 : q75 fastWheel 3284447 = 496405933807 := by rough_kernel_refl
private theorem leaf77 : q76 fastWheel 3206059 = 471260786476 := by rough_kernel_refl
private theorem leaf78 : q77 fastWheel 3190828 = 465276681491 := by rough_kernel_refl
private theorem leaf79 : q78 fastWheel 3116795 = 442372509808 := by rough_kernel_refl
private theorem leaf80 : q79 fastWheel 3102399 = 436910899808 := by rough_kernel_refl
private theorem leaf81 : q80 fastWheel 3059997 = 423590451220 := by rough_kernel_refl
private theorem leaf82 : q81 fastWheel 3032367 = 414681438622 := by rough_kernel_refl
private theorem leaf83 : q82 fastWheel 2991845 = 402398747456 := by rough_kernel_refl
private theorem leaf84 : q83 fastWheel 2939472 = 387145246917 := by rough_kernel_refl
private theorem leaf85 : q84 fastWheel 2913967 = 379248172064 := by rough_kernel_refl
private theorem leaf86 : q85 fastWheel 2901379 = 374869079088 := by rough_kernel_refl
private theorem leaf87 : q86 fastWheel 2876528 = 367383693706 := by rough_kernel_refl
private theorem leaf88 : q87 fastWheel 2804465 = 347923254174 := by rough_kernel_refl
private theorem leaf89 : q88 fastWheel 2758395 = 335440473635 := by rough_kernel_refl
private theorem leaf90 : q89 fastWheel 2735924 = 329040104337 := by rough_kernel_refl
private theorem leaf91 : q90 fastWheel 2692061 = 317531700390 := by rough_kernel_refl
private theorem leaf92 : q91 fastWheel 2670653 = 311590568722 := by rough_kernel_refl
private theorem leaf93 : q92 fastWheel 2639172 = 303362413939 := by rough_kernel_refl
private theorem leaf94 : q93 fastWheel 2578385 = 288556521556 := by rough_kernel_refl
private theorem leaf95 : q94 fastWheel 2568525 = 285528041184 := by rough_kernel_refl
private theorem leaf96 : q95 fastWheel 2483066 = 265876164780 := by rough_kernel_refl

theorem section3 (s72 : q72 fastWheel 1343338849 = 84343859205306681) :
    q96 fastWheel 1343338849 = 80081739413148378 := by
  have s73 : q73 fastWheel 1343338849 = 84128190748220462 := link73 (by decide) s72 leaf73 (by decide)
  have s74 : q74 fastWheel 1343338849 = 83917638743374937 := link74 (by decide) s73 leaf74 (by decide)
  have s75 : q75 fastWheel 1343338849 = 83709853856110980 := link75 (by decide) s74 leaf75 (by decide)
  have s76 : q76 fastWheel 1343338849 = 83506823835027709 := link76 (by decide) s75 leaf76 (by decide)
  have s77 : q77 fastWheel 1343338849 = 83309365571652308 := link77 (by decide) s76 leaf77 (by decide)
  have s78 : q78 fastWheel 1343338849 = 83113484095108433 := link78 (by decide) s77 leaf78 (by decide)
  have s79 : q79 fastWheel 1343338849 = 82922821550077632 := link79 (by decide) s78 leaf79 (by decide)
  have s80 : q80 fastWheel 1343338849 = 82733639137374912 := link80 (by decide) s79 leaf80 (by decide)
  have s81 : q81 fastWheel 1343338849 = 82547682936489371 := link81 (by decide) s80 leaf81 (by decide)
  have s82 : q82 fastWheel 1343338849 = 82363979066639945 := link82 (by decide) s81 leaf82 (by decide)
  have s83 : q83 fastWheel 1343338849 = 82183302036792268 := link83 (by decide) s82 leaf83 (by decide)
  have s84 : q84 fastWheel 1343338849 = 82006376667054723 := link84 (by decide) s83 leaf84 (by decide)
  have s85 : q85 fastWheel 1343338849 = 81831543268118348 := link85 (by decide) s84 leaf85 (by decide)
  have s86 : q86 fastWheel 1343338849 = 81657978893135554 := link86 (by decide) s85 leaf86 (by decide)
  have s87 : q87 fastWheel 1343338849 = 81486410717100623 := link87 (by decide) s86 leaf87 (by decide)
  have s88 : q88 fastWheel 1343338849 = 81319755487730097 := link88 (by decide) s87 leaf88 (by decide)
  have s89 : q89 fastWheel 1343338849 = 81156395986838585 := link89 (by decide) s88 leaf89 (by decide)
  have s90 : q90 fastWheel 1343338849 = 80994837305697204 := link90 (by decide) s89 leaf90 (by decide)
  have s91 : q91 fastWheel 1343338849 = 80836388997700057 := link91 (by decide) s90 leaf91 (by decide)
  have s92 : q92 fastWheel 1343338849 = 80679658952465499 := link92 (by decide) s91 leaf92 (by decide)
  have s93 : q93 fastWheel 1343338849 = 80525247494988399 := link93 (by decide) s92 leaf93 (by decide)
  have s94 : q94 fastWheel 1343338849 = 80374909559005231 := link94 (by decide) s93 leaf94 (by decide)
  have s95 : q95 fastWheel 1343338849 = 80225578405531086 := link95 (by decide) s94 leaf95 (by decide)
  have s96 : q96 fastWheel 1343338849 = 80081739413148378 := link96 (by decide) s95 leaf96 (by decide)
  exact s96

#print axioms section3

end OMA.S_mo_212985.FourthSpecialized
