import AvaliacaoDosParesEmBlocos
import CertificadoDaMascaraQuadrada

namespace OMA.S_mo_212985.TerminalParity

open scoped BigOperators

set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option exponentiation.threshold 485137

attribute [local irreducible] squarefreePairBlock

private theorem checkedSlice {n cap first width mask result : ℕ}
    (hresult : maskedPairBlock n cap first width mask = result)
    (hfirst : 0 < first) (hslice : first - 1 + width ≤ 485137)
    (hsliceValue : (squareMask485137 / 2 ^ (first - 1)) % 2 ^ width = mask) :
    squarefreePairBlock n cap first width = result := by
  have hstart : 1 + (first - 1) = first := by omega
  have hmask : ∀ i < width, (!mask.testBit i) = decide (Squarefree (first + i)) := by
    intro i hi
    simpa only [squarefreeMaskBit, Nat.shiftRight_eq_div_pow, hsliceValue, hstart] using
      squarefreeMaskSliceBit_eq_decide squareMask485137_eq (by decide) (by decide) hslice hi
  exact (maskedPairBlock_eq n cap first width mask hmask).symm.trans hresult

private theorem checkedAppend {n cap first next leftWidth rightWidth width leftSum rightSum result : ℕ}
    (left : squarefreePairBlock n cap first leftWidth = leftSum)
    (right : squarefreePairBlock n cap next rightWidth = rightSum)
    (hnext : first + leftWidth = next) (hwidth : leftWidth + rightWidth = width)
    (hresult : leftSum + rightSum = result) : squarefreePairBlock n cap first width = result := by
  have hright : squarefreePairBlock n cap (first + leftWidth) rightWidth = rightSum := by
    rw [hnext]
    exact right
  simpa only [hwidth, hresult] using squarefreePairBlock_append left hright


-- 2 blocks covering 1 through 5989 for N = 35872267.

private theorem block_35872267_0 : squarefreePairBlock 35872267 5989 1 4096 = 454258704 :=
  checkedSlice raw_35872267_0 (by decide) (by decide) rfl
private theorem block_35872267_1 : squarefreePairBlock 35872267 5989 4097 1893 = 84 :=
  checkedSlice raw_35872267_1 (by decide) (by decide) rfl
private theorem combined_35872267_1_5989 : squarefreePairBlock 35872267 5989 1 5989 = 454258788 :=
  checkedAppend block_35872267_0 block_35872267_1 rfl rfl rfl

private theorem total_35872267 : squarefreePairBlock 35872267 5989 1 5989 = 454258788 :=
  combined_35872267_1_5989

theorem pair_count_35872267_zmod_two :
    (∑ a ∈ Finset.Icc 1 (Nat.sqrt 35872267), ∑ b ∈ Finset.Ioc a (35872267 / a),
      if a.Coprime b then (1 : ZMod 2) else 0) = 0 := by
  have hsqrt : Nat.sqrt 35872267 = 5989 := (Nat.eq_sqrt.mpr (by decide)).symm
  calc
    _ = (squarefreePairBlock 35872267 (Nat.sqrt 35872267) 1 (Nat.sqrt 35872267) : ZMod 2) :=
      coprime_pair_count_eq_squarefreePairBlock 35872267
    _ = (squarefreePairBlock 35872267 5989 1 5989 : ZMod 2) := by rw [hsqrt]
    _ = ((454258788 : ℕ) : ZMod 2) := congrArg (fun k : ℕ => (k : ZMod 2)) total_35872267
    _ = 0 := (ZMod.natCast_eq_natCast_iff' 454258788 0 2).mpr (by decide)

-- 135 blocks covering 1 through 485137 for N = 235357947067.

private theorem block_235357947067_0 : squarefreePairBlock 235357947067 485137 1 1 = 3099523259583 :=
  checkedSlice raw_235357947067_0 (by decide) (by decide) rfl
private theorem block_235357947067_1 : squarefreePairBlock 235357947067 485137 2 1 = 734096330555 :=
  checkedSlice raw_235357947067_1 (by decide) (by decide) rfl
private theorem block_235357947067_2 : squarefreePairBlock 235357947067 485137 3 1 = 315661738012 :=
  checkedSlice raw_235357947067_2 (by decide) (by decide) rfl
private theorem block_235357947067_3 : squarefreePairBlock 235357947067 485137 4 2 = 108829131473 :=
  checkedSlice raw_235357947067_3 (by decide) (by decide) rfl
private theorem block_235357947067_4 : squarefreePairBlock 235357947067 485137 6 4 = 128292717654 :=
  checkedSlice raw_235357947067_4 (by decide) (by decide) rfl
private theorem block_235357947067_5 : squarefreePairBlock 235357947067 485137 10 4 = 61295884465 :=
  checkedSlice raw_235357947067_5 (by decide) (by decide) rfl
private theorem block_235357947067_6 : squarefreePairBlock 235357947067 485137 14 8 = 44075273746 :=
  checkedSlice raw_235357947067_6 (by decide) (by decide) rfl
private theorem block_235357947067_7 : squarefreePairBlock 235357947067 485137 22 15 = 26398638913 :=
  checkedSlice raw_235357947067_7 (by decide) (by decide) rfl
private theorem block_235357947067_8 : squarefreePairBlock 235357947067 485137 37 25 = 15285087451 :=
  checkedSlice raw_235357947067_8 (by decide) (by decide) rfl
private theorem block_235357947067_9 : squarefreePairBlock 235357947067 485137 62 41 = 8329235189 :=
  checkedSlice raw_235357947067_9 (by decide) (by decide) rfl
private theorem block_235357947067_10 : squarefreePairBlock 235357947067 485137 103 71 = 4722673407 :=
  checkedSlice raw_235357947067_10 (by decide) (by decide) rfl
private theorem block_235357947067_11 : squarefreePairBlock 235357947067 485137 174 113 = 2643115223 :=
  checkedSlice raw_235357947067_11 (by decide) (by decide) rfl
private theorem block_235357947067_12 : squarefreePairBlock 235357947067 485137 287 198 = 1471186997 :=
  checkedSlice raw_235357947067_12 (by decide) (by decide) rfl
private theorem block_235357947067_13 : squarefreePairBlock 235357947067 485137 485 336 = 810430721 :=
  checkedSlice raw_235357947067_13 (by decide) (by decide) rfl
private theorem block_235357947067_14 : squarefreePairBlock 235357947067 485137 821 569 = 441276908 :=
  checkedSlice raw_235357947067_14 (by decide) (by decide) rfl
private theorem block_235357947067_15 : squarefreePairBlock 235357947067 485137 1390 967 = 239640778 :=
  checkedSlice raw_235357947067_15 (by decide) (by decide) rfl
private theorem block_235357947067_16 : squarefreePairBlock 235357947067 485137 2357 1633 = 128436556 :=
  checkedSlice raw_235357947067_16 (by decide) (by decide) rfl
private theorem block_235357947067_17 : squarefreePairBlock 235357947067 485137 3990 2776 = 68168985 :=
  checkedSlice raw_235357947067_17 (by decide) (by decide) rfl
private theorem block_235357947067_18 : squarefreePairBlock 235357947067 485137 6766 4096 = 32895851 :=
  checkedSlice raw_235357947067_18 (by decide) (by decide) rfl
private theorem block_235357947067_19 : squarefreePairBlock 235357947067 485137 10862 4096 = 13376581 :=
  checkedSlice raw_235357947067_19 (by decide) (by decide) rfl
private theorem block_235357947067_20 : squarefreePairBlock 235357947067 485137 14958 4096 = 7052337 :=
  checkedSlice raw_235357947067_20 (by decide) (by decide) rfl
private theorem block_235357947067_21 : squarefreePairBlock 235357947067 485137 19054 4096 = 4246344 :=
  checkedSlice raw_235357947067_21 (by decide) (by decide) rfl
private theorem block_235357947067_22 : squarefreePairBlock 235357947067 485137 23150 4096 = 2800447 :=
  checkedSlice raw_235357947067_22 (by decide) (by decide) rfl
private theorem block_235357947067_23 : squarefreePairBlock 235357947067 485137 27246 4096 = 1964039 :=
  checkedSlice raw_235357947067_23 (by decide) (by decide) rfl
private theorem block_235357947067_24 : squarefreePairBlock 235357947067 485137 31342 4096 = 1434581 :=
  checkedSlice raw_235357947067_24 (by decide) (by decide) rfl
private theorem block_235357947067_25 : squarefreePairBlock 235357947067 485137 35438 4096 = 1088096 :=
  checkedSlice raw_235357947067_25 (by decide) (by decide) rfl
private theorem block_235357947067_26 : squarefreePairBlock 235357947067 485137 39534 4096 = 850778 :=
  checkedSlice raw_235357947067_26 (by decide) (by decide) rfl
private theorem block_235357947067_27 : squarefreePairBlock 235357947067 485137 43630 4096 = 676826 :=
  checkedSlice raw_235357947067_27 (by decide) (by decide) rfl
private theorem block_235357947067_28 : squarefreePairBlock 235357947067 485137 47726 4096 = 546543 :=
  checkedSlice raw_235357947067_28 (by decide) (by decide) rfl
private theorem block_235357947067_29 : squarefreePairBlock 235357947067 485137 51822 4096 = 448945 :=
  checkedSlice raw_235357947067_29 (by decide) (by decide) rfl
private theorem block_235357947067_30 : squarefreePairBlock 235357947067 485137 55918 4096 = 374533 :=
  checkedSlice raw_235357947067_30 (by decide) (by decide) rfl
private theorem block_235357947067_31 : squarefreePairBlock 235357947067 485137 60014 4096 = 316799 :=
  checkedSlice raw_235357947067_31 (by decide) (by decide) rfl
private theorem block_235357947067_32 : squarefreePairBlock 235357947067 485137 64110 4096 = 269400 :=
  checkedSlice raw_235357947067_32 (by decide) (by decide) rfl
private theorem block_235357947067_33 : squarefreePairBlock 235357947067 485137 68206 4096 = 231600 :=
  checkedSlice raw_235357947067_33 (by decide) (by decide) rfl
private theorem block_235357947067_34 : squarefreePairBlock 235357947067 485137 72302 4096 = 199630 :=
  checkedSlice raw_235357947067_34 (by decide) (by decide) rfl
private theorem block_235357947067_35 : squarefreePairBlock 235357947067 485137 76398 4096 = 173429 :=
  checkedSlice raw_235357947067_35 (by decide) (by decide) rfl
private theorem block_235357947067_36 : squarefreePairBlock 235357947067 485137 80494 4096 = 153187 :=
  checkedSlice raw_235357947067_36 (by decide) (by decide) rfl
private theorem block_235357947067_37 : squarefreePairBlock 235357947067 485137 84590 4096 = 135677 :=
  checkedSlice raw_235357947067_37 (by decide) (by decide) rfl
private theorem block_235357947067_38 : squarefreePairBlock 235357947067 485137 88686 4096 = 118320 :=
  checkedSlice raw_235357947067_38 (by decide) (by decide) rfl
private theorem block_235357947067_39 : squarefreePairBlock 235357947067 485137 92782 4096 = 105557 :=
  checkedSlice raw_235357947067_39 (by decide) (by decide) rfl
private theorem block_235357947067_40 : squarefreePairBlock 235357947067 485137 96878 4096 = 95147 :=
  checkedSlice raw_235357947067_40 (by decide) (by decide) rfl
private theorem block_235357947067_41 : squarefreePairBlock 235357947067 485137 100974 4096 = 85274 :=
  checkedSlice raw_235357947067_41 (by decide) (by decide) rfl
private theorem block_235357947067_42 : squarefreePairBlock 235357947067 485137 105070 4096 = 77070 :=
  checkedSlice raw_235357947067_42 (by decide) (by decide) rfl
private theorem block_235357947067_43 : squarefreePairBlock 235357947067 485137 109166 4096 = 68389 :=
  checkedSlice raw_235357947067_43 (by decide) (by decide) rfl
private theorem block_235357947067_44 : squarefreePairBlock 235357947067 485137 113262 4096 = 61608 :=
  checkedSlice raw_235357947067_44 (by decide) (by decide) rfl
private theorem block_235357947067_45 : squarefreePairBlock 235357947067 485137 117358 4096 = 57296 :=
  checkedSlice raw_235357947067_45 (by decide) (by decide) rfl
private theorem block_235357947067_46 : squarefreePairBlock 235357947067 485137 121454 4096 = 52026 :=
  checkedSlice raw_235357947067_46 (by decide) (by decide) rfl
private theorem block_235357947067_47 : squarefreePairBlock 235357947067 485137 125550 4096 = 47348 :=
  checkedSlice raw_235357947067_47 (by decide) (by decide) rfl
private theorem block_235357947067_48 : squarefreePairBlock 235357947067 485137 129646 4096 = 42295 :=
  checkedSlice raw_235357947067_48 (by decide) (by decide) rfl
private theorem block_235357947067_49 : squarefreePairBlock 235357947067 485137 133742 4096 = 40319 :=
  checkedSlice raw_235357947067_49 (by decide) (by decide) rfl
private theorem block_235357947067_50 : squarefreePairBlock 235357947067 485137 137838 4096 = 36463 :=
  checkedSlice raw_235357947067_50 (by decide) (by decide) rfl
private theorem block_235357947067_51 : squarefreePairBlock 235357947067 485137 141934 4096 = 32409 :=
  checkedSlice raw_235357947067_51 (by decide) (by decide) rfl
private theorem block_235357947067_52 : squarefreePairBlock 235357947067 485137 146030 4096 = 29979 :=
  checkedSlice raw_235357947067_52 (by decide) (by decide) rfl
private theorem block_235357947067_53 : squarefreePairBlock 235357947067 485137 150126 4096 = 28894 :=
  checkedSlice raw_235357947067_53 (by decide) (by decide) rfl
private theorem block_235357947067_54 : squarefreePairBlock 235357947067 485137 154222 4096 = 24880 :=
  checkedSlice raw_235357947067_54 (by decide) (by decide) rfl
private theorem block_235357947067_55 : squarefreePairBlock 235357947067 485137 158318 4096 = 24414 :=
  checkedSlice raw_235357947067_55 (by decide) (by decide) rfl
private theorem block_235357947067_56 : squarefreePairBlock 235357947067 485137 162414 4096 = 22401 :=
  checkedSlice raw_235357947067_56 (by decide) (by decide) rfl
private theorem block_235357947067_57 : squarefreePairBlock 235357947067 485137 166510 4096 = 22464 :=
  checkedSlice raw_235357947067_57 (by decide) (by decide) rfl
private theorem block_235357947067_58 : squarefreePairBlock 235357947067 485137 170606 4096 = 18508 :=
  checkedSlice raw_235357947067_58 (by decide) (by decide) rfl
private theorem block_235357947067_59 : squarefreePairBlock 235357947067 485137 174702 4096 = 17444 :=
  checkedSlice raw_235357947067_59 (by decide) (by decide) rfl
private theorem block_235357947067_60 : squarefreePairBlock 235357947067 485137 178798 4096 = 17451 :=
  checkedSlice raw_235357947067_60 (by decide) (by decide) rfl
private theorem block_235357947067_61 : squarefreePairBlock 235357947067 485137 182894 4096 = 15237 :=
  checkedSlice raw_235357947067_61 (by decide) (by decide) rfl
private theorem block_235357947067_62 : squarefreePairBlock 235357947067 485137 186990 4096 = 14922 :=
  checkedSlice raw_235357947067_62 (by decide) (by decide) rfl
private theorem block_235357947067_63 : squarefreePairBlock 235357947067 485137 191086 4096 = 14922 :=
  checkedSlice raw_235357947067_63 (by decide) (by decide) rfl
private theorem block_235357947067_64 : squarefreePairBlock 235357947067 485137 195182 4096 = 13440 :=
  checkedSlice raw_235357947067_64 (by decide) (by decide) rfl
private theorem block_235357947067_65 : squarefreePairBlock 235357947067 485137 199278 4096 = 9968 :=
  checkedSlice raw_235357947067_65 (by decide) (by decide) rfl
private theorem block_235357947067_66 : squarefreePairBlock 235357947067 485137 203374 4096 = 9956 :=
  checkedSlice raw_235357947067_66 (by decide) (by decide) rfl
private theorem block_235357947067_67 : squarefreePairBlock 235357947067 485137 207470 4096 = 9976 :=
  checkedSlice raw_235357947067_67 (by decide) (by decide) rfl
private theorem block_235357947067_68 : squarefreePairBlock 235357947067 485137 211566 4096 = 9968 :=
  checkedSlice raw_235357947067_68 (by decide) (by decide) rfl
private theorem block_235357947067_69 : squarefreePairBlock 235357947067 485137 215662 4096 = 8250 :=
  checkedSlice raw_235357947067_69 (by decide) (by decide) rfl
private theorem block_235357947067_70 : squarefreePairBlock 235357947067 485137 219758 4096 = 7464 :=
  checkedSlice raw_235357947067_70 (by decide) (by decide) rfl
private theorem block_235357947067_71 : squarefreePairBlock 235357947067 485137 223854 4096 = 7482 :=
  checkedSlice raw_235357947067_71 (by decide) (by decide) rfl
private theorem block_235357947067_72 : squarefreePairBlock 235357947067 485137 227950 4096 = 7461 :=
  checkedSlice raw_235357947067_72 (by decide) (by decide) rfl
private theorem block_235357947067_73 : squarefreePairBlock 235357947067 485137 232046 4096 = 7488 :=
  checkedSlice raw_235357947067_73 (by decide) (by decide) rfl
private theorem block_235357947067_74 : squarefreePairBlock 235357947067 485137 236142 4096 = 7464 :=
  checkedSlice raw_235357947067_74 (by decide) (by decide) rfl
private theorem block_235357947067_75 : squarefreePairBlock 235357947067 485137 240238 4096 = 6382 :=
  checkedSlice raw_235357947067_75 (by decide) (by decide) rfl
private theorem block_235357947067_76 : squarefreePairBlock 235357947067 485137 244334 4096 = 4984 :=
  checkedSlice raw_235357947067_76 (by decide) (by decide) rfl
private theorem block_235357947067_77 : squarefreePairBlock 235357947067 485137 248430 4096 = 4986 :=
  checkedSlice raw_235357947067_77 (by decide) (by decide) rfl
private theorem block_235357947067_78 : squarefreePairBlock 235357947067 485137 252526 4096 = 4970 :=
  checkedSlice raw_235357947067_78 (by decide) (by decide) rfl
private theorem block_235357947067_79 : squarefreePairBlock 235357947067 485137 256622 4096 = 4988 :=
  checkedSlice raw_235357947067_79 (by decide) (by decide) rfl
private theorem block_235357947067_80 : squarefreePairBlock 235357947067 485137 260718 4096 = 4978 :=
  checkedSlice raw_235357947067_80 (by decide) (by decide) rfl
private theorem block_235357947067_81 : squarefreePairBlock 235357947067 485137 264814 4096 = 4980 :=
  checkedSlice raw_235357947067_81 (by decide) (by decide) rfl
private theorem block_235357947067_82 : squarefreePairBlock 235357947067 485137 268910 4096 = 4976 :=
  checkedSlice raw_235357947067_82 (by decide) (by decide) rfl
private theorem block_235357947067_83 : squarefreePairBlock 235357947067 485137 273006 4096 = 4984 :=
  checkedSlice raw_235357947067_83 (by decide) (by decide) rfl
private theorem block_235357947067_84 : squarefreePairBlock 235357947067 485137 277102 4096 = 4315 :=
  checkedSlice raw_235357947067_84 (by decide) (by decide) rfl
private theorem block_235357947067_85 : squarefreePairBlock 235357947067 485137 281198 4096 = 2497 :=
  checkedSlice raw_235357947067_85 (by decide) (by decide) rfl
private theorem block_235357947067_86 : squarefreePairBlock 235357947067 485137 285294 4096 = 2489 :=
  checkedSlice raw_235357947067_86 (by decide) (by decide) rfl
private theorem block_235357947067_87 : squarefreePairBlock 235357947067 485137 289390 4096 = 2487 :=
  checkedSlice raw_235357947067_87 (by decide) (by decide) rfl
private theorem block_235357947067_88 : squarefreePairBlock 235357947067 485137 293486 4096 = 2493 :=
  checkedSlice raw_235357947067_88 (by decide) (by decide) rfl
private theorem block_235357947067_89 : squarefreePairBlock 235357947067 485137 297582 4096 = 2484 :=
  checkedSlice raw_235357947067_89 (by decide) (by decide) rfl
private theorem block_235357947067_90 : squarefreePairBlock 235357947067 485137 301678 4096 = 2497 :=
  checkedSlice raw_235357947067_90 (by decide) (by decide) rfl
private theorem block_235357947067_91 : squarefreePairBlock 235357947067 485137 305774 4096 = 2491 :=
  checkedSlice raw_235357947067_91 (by decide) (by decide) rfl
private theorem block_235357947067_92 : squarefreePairBlock 235357947067 485137 309870 4096 = 2492 :=
  checkedSlice raw_235357947067_92 (by decide) (by decide) rfl
private theorem block_235357947067_93 : squarefreePairBlock 235357947067 485137 313966 4096 = 2492 :=
  checkedSlice raw_235357947067_93 (by decide) (by decide) rfl
private theorem block_235357947067_94 : squarefreePairBlock 235357947067 485137 318062 4096 = 2485 :=
  checkedSlice raw_235357947067_94 (by decide) (by decide) rfl
private theorem block_235357947067_95 : squarefreePairBlock 235357947067 485137 322158 4096 = 2493 :=
  checkedSlice raw_235357947067_95 (by decide) (by decide) rfl
private theorem block_235357947067_96 : squarefreePairBlock 235357947067 485137 326254 4096 = 2489 :=
  checkedSlice raw_235357947067_96 (by decide) (by decide) rfl
private theorem block_235357947067_97 : squarefreePairBlock 235357947067 485137 330350 4096 = 2490 :=
  checkedSlice raw_235357947067_97 (by decide) (by decide) rfl
private theorem block_235357947067_98 : squarefreePairBlock 235357947067 485137 334446 4096 = 2493 :=
  checkedSlice raw_235357947067_98 (by decide) (by decide) rfl
private theorem block_235357947067_99 : squarefreePairBlock 235357947067 485137 338542 4096 = 2493 :=
  checkedSlice raw_235357947067_99 (by decide) (by decide) rfl
private theorem block_235357947067_100 : squarefreePairBlock 235357947067 485137 342638 4096 = 248 :=
  checkedSlice raw_235357947067_100 (by decide) (by decide) rfl
private theorem block_235357947067_101 : squarefreePairBlock 235357947067 485137 346734 4096 = 0 :=
  checkedSlice raw_235357947067_101 (by decide) (by decide) rfl
private theorem block_235357947067_102 : squarefreePairBlock 235357947067 485137 350830 4096 = 0 :=
  checkedSlice raw_235357947067_102 (by decide) (by decide) rfl
private theorem block_235357947067_103 : squarefreePairBlock 235357947067 485137 354926 4096 = 0 :=
  checkedSlice raw_235357947067_103 (by decide) (by decide) rfl
private theorem block_235357947067_104 : squarefreePairBlock 235357947067 485137 359022 4096 = 0 :=
  checkedSlice raw_235357947067_104 (by decide) (by decide) rfl
private theorem block_235357947067_105 : squarefreePairBlock 235357947067 485137 363118 4096 = 0 :=
  checkedSlice raw_235357947067_105 (by decide) (by decide) rfl
private theorem block_235357947067_106 : squarefreePairBlock 235357947067 485137 367214 4096 = 0 :=
  checkedSlice raw_235357947067_106 (by decide) (by decide) rfl
private theorem block_235357947067_107 : squarefreePairBlock 235357947067 485137 371310 4096 = 0 :=
  checkedSlice raw_235357947067_107 (by decide) (by decide) rfl
private theorem block_235357947067_108 : squarefreePairBlock 235357947067 485137 375406 4096 = 0 :=
  checkedSlice raw_235357947067_108 (by decide) (by decide) rfl
private theorem block_235357947067_109 : squarefreePairBlock 235357947067 485137 379502 4096 = 0 :=
  checkedSlice raw_235357947067_109 (by decide) (by decide) rfl
private theorem block_235357947067_110 : squarefreePairBlock 235357947067 485137 383598 4096 = 0 :=
  checkedSlice raw_235357947067_110 (by decide) (by decide) rfl
private theorem block_235357947067_111 : squarefreePairBlock 235357947067 485137 387694 4096 = 0 :=
  checkedSlice raw_235357947067_111 (by decide) (by decide) rfl
private theorem block_235357947067_112 : squarefreePairBlock 235357947067 485137 391790 4096 = 0 :=
  checkedSlice raw_235357947067_112 (by decide) (by decide) rfl
private theorem block_235357947067_113 : squarefreePairBlock 235357947067 485137 395886 4096 = 0 :=
  checkedSlice raw_235357947067_113 (by decide) (by decide) rfl
private theorem block_235357947067_114 : squarefreePairBlock 235357947067 485137 399982 4096 = 0 :=
  checkedSlice raw_235357947067_114 (by decide) (by decide) rfl
private theorem block_235357947067_115 : squarefreePairBlock 235357947067 485137 404078 4096 = 0 :=
  checkedSlice raw_235357947067_115 (by decide) (by decide) rfl
private theorem block_235357947067_116 : squarefreePairBlock 235357947067 485137 408174 4096 = 0 :=
  checkedSlice raw_235357947067_116 (by decide) (by decide) rfl
private theorem block_235357947067_117 : squarefreePairBlock 235357947067 485137 412270 4096 = 0 :=
  checkedSlice raw_235357947067_117 (by decide) (by decide) rfl
private theorem block_235357947067_118 : squarefreePairBlock 235357947067 485137 416366 4096 = 0 :=
  checkedSlice raw_235357947067_118 (by decide) (by decide) rfl
private theorem block_235357947067_119 : squarefreePairBlock 235357947067 485137 420462 4096 = 0 :=
  checkedSlice raw_235357947067_119 (by decide) (by decide) rfl
private theorem block_235357947067_120 : squarefreePairBlock 235357947067 485137 424558 4096 = 0 :=
  checkedSlice raw_235357947067_120 (by decide) (by decide) rfl
private theorem block_235357947067_121 : squarefreePairBlock 235357947067 485137 428654 4096 = 0 :=
  checkedSlice raw_235357947067_121 (by decide) (by decide) rfl
private theorem block_235357947067_122 : squarefreePairBlock 235357947067 485137 432750 4096 = 0 :=
  checkedSlice raw_235357947067_122 (by decide) (by decide) rfl
private theorem block_235357947067_123 : squarefreePairBlock 235357947067 485137 436846 4096 = 0 :=
  checkedSlice raw_235357947067_123 (by decide) (by decide) rfl
private theorem block_235357947067_124 : squarefreePairBlock 235357947067 485137 440942 4096 = 0 :=
  checkedSlice raw_235357947067_124 (by decide) (by decide) rfl
private theorem block_235357947067_125 : squarefreePairBlock 235357947067 485137 445038 4096 = 0 :=
  checkedSlice raw_235357947067_125 (by decide) (by decide) rfl
private theorem block_235357947067_126 : squarefreePairBlock 235357947067 485137 449134 4096 = 0 :=
  checkedSlice raw_235357947067_126 (by decide) (by decide) rfl
private theorem block_235357947067_127 : squarefreePairBlock 235357947067 485137 453230 4096 = 0 :=
  checkedSlice raw_235357947067_127 (by decide) (by decide) rfl
private theorem block_235357947067_128 : squarefreePairBlock 235357947067 485137 457326 4096 = 0 :=
  checkedSlice raw_235357947067_128 (by decide) (by decide) rfl
private theorem block_235357947067_129 : squarefreePairBlock 235357947067 485137 461422 4096 = 0 :=
  checkedSlice raw_235357947067_129 (by decide) (by decide) rfl
private theorem block_235357947067_130 : squarefreePairBlock 235357947067 485137 465518 4096 = 0 :=
  checkedSlice raw_235357947067_130 (by decide) (by decide) rfl
private theorem block_235357947067_131 : squarefreePairBlock 235357947067 485137 469614 4096 = 0 :=
  checkedSlice raw_235357947067_131 (by decide) (by decide) rfl
private theorem block_235357947067_132 : squarefreePairBlock 235357947067 485137 473710 4096 = 0 :=
  checkedSlice raw_235357947067_132 (by decide) (by decide) rfl
private theorem block_235357947067_133 : squarefreePairBlock 235357947067 485137 477806 4096 = 0 :=
  checkedSlice raw_235357947067_133 (by decide) (by decide) rfl
private theorem block_235357947067_134 : squarefreePairBlock 235357947067 485137 481902 3236 = 0 :=
  checkedSlice raw_235357947067_134 (by decide) (by decide) rfl
private theorem combined_235357947067_1_2 : squarefreePairBlock 235357947067 485137 1 2 = 3833619590138 :=
  checkedAppend block_235357947067_0 block_235357947067_1 rfl rfl rfl
private theorem combined_235357947067_3_3 : squarefreePairBlock 235357947067 485137 3 3 = 424490869485 :=
  checkedAppend block_235357947067_2 block_235357947067_3 rfl rfl rfl
private theorem combined_235357947067_1_5 : squarefreePairBlock 235357947067 485137 1 5 = 4258110459623 :=
  checkedAppend combined_235357947067_1_2 combined_235357947067_3_3 rfl rfl rfl
private theorem combined_235357947067_6_8 : squarefreePairBlock 235357947067 485137 6 8 = 189588602119 :=
  checkedAppend block_235357947067_4 block_235357947067_5 rfl rfl rfl
private theorem combined_235357947067_14_23 : squarefreePairBlock 235357947067 485137 14 23 = 70473912659 :=
  checkedAppend block_235357947067_6 block_235357947067_7 rfl rfl rfl
private theorem combined_235357947067_6_31 : squarefreePairBlock 235357947067 485137 6 31 = 260062514778 :=
  checkedAppend combined_235357947067_6_8 combined_235357947067_14_23 rfl rfl rfl
private theorem combined_235357947067_1_36 : squarefreePairBlock 235357947067 485137 1 36 = 4518172974401 :=
  checkedAppend combined_235357947067_1_5 combined_235357947067_6_31 rfl rfl rfl
private theorem combined_235357947067_37_66 : squarefreePairBlock 235357947067 485137 37 66 = 23614322640 :=
  checkedAppend block_235357947067_8 block_235357947067_9 rfl rfl rfl
private theorem combined_235357947067_103_184 : squarefreePairBlock 235357947067 485137 103 184 = 7365788630 :=
  checkedAppend block_235357947067_10 block_235357947067_11 rfl rfl rfl
private theorem combined_235357947067_37_250 : squarefreePairBlock 235357947067 485137 37 250 = 30980111270 :=
  checkedAppend combined_235357947067_37_66 combined_235357947067_103_184 rfl rfl rfl
private theorem combined_235357947067_287_534 : squarefreePairBlock 235357947067 485137 287 534 = 2281617718 :=
  checkedAppend block_235357947067_12 block_235357947067_13 rfl rfl rfl
private theorem combined_235357947067_821_1536 : squarefreePairBlock 235357947067 485137 821 1536 = 680917686 :=
  checkedAppend block_235357947067_14 block_235357947067_15 rfl rfl rfl
private theorem combined_235357947067_287_2070 : squarefreePairBlock 235357947067 485137 287 2070 = 2962535404 :=
  checkedAppend combined_235357947067_287_534 combined_235357947067_821_1536 rfl rfl rfl
private theorem combined_235357947067_37_2320 : squarefreePairBlock 235357947067 485137 37 2320 = 33942646674 :=
  checkedAppend combined_235357947067_37_250 combined_235357947067_287_2070 rfl rfl rfl
private theorem combined_235357947067_1_2356 : squarefreePairBlock 235357947067 485137 1 2356 = 4552115621075 :=
  checkedAppend combined_235357947067_1_36 combined_235357947067_37_2320 rfl rfl rfl
private theorem combined_235357947067_2357_4409 : squarefreePairBlock 235357947067 485137 2357 4409 = 196605541 :=
  checkedAppend block_235357947067_16 block_235357947067_17 rfl rfl rfl
private theorem combined_235357947067_6766_8192 : squarefreePairBlock 235357947067 485137 6766 8192 = 46272432 :=
  checkedAppend block_235357947067_18 block_235357947067_19 rfl rfl rfl
private theorem combined_235357947067_2357_12601 : squarefreePairBlock 235357947067 485137 2357 12601 = 242877973 :=
  checkedAppend combined_235357947067_2357_4409 combined_235357947067_6766_8192 rfl rfl rfl
private theorem combined_235357947067_14958_8192 : squarefreePairBlock 235357947067 485137 14958 8192 = 11298681 :=
  checkedAppend block_235357947067_20 block_235357947067_21 rfl rfl rfl
private theorem combined_235357947067_23150_8192 : squarefreePairBlock 235357947067 485137 23150 8192 = 4764486 :=
  checkedAppend block_235357947067_22 block_235357947067_23 rfl rfl rfl
private theorem combined_235357947067_14958_16384 : squarefreePairBlock 235357947067 485137 14958 16384 = 16063167 :=
  checkedAppend combined_235357947067_14958_8192 combined_235357947067_23150_8192 rfl rfl rfl
private theorem combined_235357947067_2357_28985 : squarefreePairBlock 235357947067 485137 2357 28985 = 258941140 :=
  checkedAppend combined_235357947067_2357_12601 combined_235357947067_14958_16384 rfl rfl rfl
private theorem combined_235357947067_31342_8192 : squarefreePairBlock 235357947067 485137 31342 8192 = 2522677 :=
  checkedAppend block_235357947067_24 block_235357947067_25 rfl rfl rfl
private theorem combined_235357947067_39534_8192 : squarefreePairBlock 235357947067 485137 39534 8192 = 1527604 :=
  checkedAppend block_235357947067_26 block_235357947067_27 rfl rfl rfl
private theorem combined_235357947067_31342_16384 : squarefreePairBlock 235357947067 485137 31342 16384 = 4050281 :=
  checkedAppend combined_235357947067_31342_8192 combined_235357947067_39534_8192 rfl rfl rfl
private theorem combined_235357947067_47726_8192 : squarefreePairBlock 235357947067 485137 47726 8192 = 995488 :=
  checkedAppend block_235357947067_28 block_235357947067_29 rfl rfl rfl
private theorem combined_235357947067_60014_8192 : squarefreePairBlock 235357947067 485137 60014 8192 = 586199 :=
  checkedAppend block_235357947067_31 block_235357947067_32 rfl rfl rfl
private theorem combined_235357947067_55918_12288 : squarefreePairBlock 235357947067 485137 55918 12288 = 960732 :=
  checkedAppend block_235357947067_30 combined_235357947067_60014_8192 rfl rfl rfl
private theorem combined_235357947067_47726_20480 : squarefreePairBlock 235357947067 485137 47726 20480 = 1956220 :=
  checkedAppend combined_235357947067_47726_8192 combined_235357947067_55918_12288 rfl rfl rfl
private theorem combined_235357947067_31342_36864 : squarefreePairBlock 235357947067 485137 31342 36864 = 6006501 :=
  checkedAppend combined_235357947067_31342_16384 combined_235357947067_47726_20480 rfl rfl rfl
private theorem combined_235357947067_2357_65849 : squarefreePairBlock 235357947067 485137 2357 65849 = 264947641 :=
  checkedAppend combined_235357947067_2357_28985 combined_235357947067_31342_36864 rfl rfl rfl
private theorem combined_235357947067_1_68205 : squarefreePairBlock 235357947067 485137 1 68205 = 4552380568716 :=
  checkedAppend combined_235357947067_1_2356 combined_235357947067_2357_65849 rfl rfl rfl
private theorem combined_235357947067_68206_8192 : squarefreePairBlock 235357947067 485137 68206 8192 = 431230 :=
  checkedAppend block_235357947067_33 block_235357947067_34 rfl rfl rfl
private theorem combined_235357947067_76398_8192 : squarefreePairBlock 235357947067 485137 76398 8192 = 326616 :=
  checkedAppend block_235357947067_35 block_235357947067_36 rfl rfl rfl
private theorem combined_235357947067_68206_16384 : squarefreePairBlock 235357947067 485137 68206 16384 = 757846 :=
  checkedAppend combined_235357947067_68206_8192 combined_235357947067_76398_8192 rfl rfl rfl
private theorem combined_235357947067_84590_8192 : squarefreePairBlock 235357947067 485137 84590 8192 = 253997 :=
  checkedAppend block_235357947067_37 block_235357947067_38 rfl rfl rfl
private theorem combined_235357947067_92782_8192 : squarefreePairBlock 235357947067 485137 92782 8192 = 200704 :=
  checkedAppend block_235357947067_39 block_235357947067_40 rfl rfl rfl
private theorem combined_235357947067_84590_16384 : squarefreePairBlock 235357947067 485137 84590 16384 = 454701 :=
  checkedAppend combined_235357947067_84590_8192 combined_235357947067_92782_8192 rfl rfl rfl
private theorem combined_235357947067_68206_32768 : squarefreePairBlock 235357947067 485137 68206 32768 = 1212547 :=
  checkedAppend combined_235357947067_68206_16384 combined_235357947067_84590_16384 rfl rfl rfl
private theorem combined_235357947067_100974_8192 : squarefreePairBlock 235357947067 485137 100974 8192 = 162344 :=
  checkedAppend block_235357947067_41 block_235357947067_42 rfl rfl rfl
private theorem combined_235357947067_109166_8192 : squarefreePairBlock 235357947067 485137 109166 8192 = 129997 :=
  checkedAppend block_235357947067_43 block_235357947067_44 rfl rfl rfl
private theorem combined_235357947067_100974_16384 : squarefreePairBlock 235357947067 485137 100974 16384 = 292341 :=
  checkedAppend combined_235357947067_100974_8192 combined_235357947067_109166_8192 rfl rfl rfl
private theorem combined_235357947067_117358_8192 : squarefreePairBlock 235357947067 485137 117358 8192 = 109322 :=
  checkedAppend block_235357947067_45 block_235357947067_46 rfl rfl rfl
private theorem combined_235357947067_129646_8192 : squarefreePairBlock 235357947067 485137 129646 8192 = 82614 :=
  checkedAppend block_235357947067_48 block_235357947067_49 rfl rfl rfl
private theorem combined_235357947067_125550_12288 : squarefreePairBlock 235357947067 485137 125550 12288 = 129962 :=
  checkedAppend block_235357947067_47 combined_235357947067_129646_8192 rfl rfl rfl
private theorem combined_235357947067_117358_20480 : squarefreePairBlock 235357947067 485137 117358 20480 = 239284 :=
  checkedAppend combined_235357947067_117358_8192 combined_235357947067_125550_12288 rfl rfl rfl
private theorem combined_235357947067_100974_36864 : squarefreePairBlock 235357947067 485137 100974 36864 = 531625 :=
  checkedAppend combined_235357947067_100974_16384 combined_235357947067_117358_20480 rfl rfl rfl
private theorem combined_235357947067_68206_69632 : squarefreePairBlock 235357947067 485137 68206 69632 = 1744172 :=
  checkedAppend combined_235357947067_68206_32768 combined_235357947067_100974_36864 rfl rfl rfl
private theorem combined_235357947067_137838_8192 : squarefreePairBlock 235357947067 485137 137838 8192 = 68872 :=
  checkedAppend block_235357947067_50 block_235357947067_51 rfl rfl rfl
private theorem combined_235357947067_146030_8192 : squarefreePairBlock 235357947067 485137 146030 8192 = 58873 :=
  checkedAppend block_235357947067_52 block_235357947067_53 rfl rfl rfl
private theorem combined_235357947067_137838_16384 : squarefreePairBlock 235357947067 485137 137838 16384 = 127745 :=
  checkedAppend combined_235357947067_137838_8192 combined_235357947067_146030_8192 rfl rfl rfl
private theorem combined_235357947067_154222_8192 : squarefreePairBlock 235357947067 485137 154222 8192 = 49294 :=
  checkedAppend block_235357947067_54 block_235357947067_55 rfl rfl rfl
private theorem combined_235357947067_162414_8192 : squarefreePairBlock 235357947067 485137 162414 8192 = 44865 :=
  checkedAppend block_235357947067_56 block_235357947067_57 rfl rfl rfl
private theorem combined_235357947067_154222_16384 : squarefreePairBlock 235357947067 485137 154222 16384 = 94159 :=
  checkedAppend combined_235357947067_154222_8192 combined_235357947067_162414_8192 rfl rfl rfl
private theorem combined_235357947067_137838_32768 : squarefreePairBlock 235357947067 485137 137838 32768 = 221904 :=
  checkedAppend combined_235357947067_137838_16384 combined_235357947067_154222_16384 rfl rfl rfl
private theorem combined_235357947067_170606_8192 : squarefreePairBlock 235357947067 485137 170606 8192 = 35952 :=
  checkedAppend block_235357947067_58 block_235357947067_59 rfl rfl rfl
private theorem combined_235357947067_178798_8192 : squarefreePairBlock 235357947067 485137 178798 8192 = 32688 :=
  checkedAppend block_235357947067_60 block_235357947067_61 rfl rfl rfl
private theorem combined_235357947067_170606_16384 : squarefreePairBlock 235357947067 485137 170606 16384 = 68640 :=
  checkedAppend combined_235357947067_170606_8192 combined_235357947067_178798_8192 rfl rfl rfl
private theorem combined_235357947067_186990_8192 : squarefreePairBlock 235357947067 485137 186990 8192 = 29844 :=
  checkedAppend block_235357947067_62 block_235357947067_63 rfl rfl rfl
private theorem combined_235357947067_199278_8192 : squarefreePairBlock 235357947067 485137 199278 8192 = 19924 :=
  checkedAppend block_235357947067_65 block_235357947067_66 rfl rfl rfl
private theorem combined_235357947067_195182_12288 : squarefreePairBlock 235357947067 485137 195182 12288 = 33364 :=
  checkedAppend block_235357947067_64 combined_235357947067_199278_8192 rfl rfl rfl
private theorem combined_235357947067_186990_20480 : squarefreePairBlock 235357947067 485137 186990 20480 = 63208 :=
  checkedAppend combined_235357947067_186990_8192 combined_235357947067_195182_12288 rfl rfl rfl
private theorem combined_235357947067_170606_36864 : squarefreePairBlock 235357947067 485137 170606 36864 = 131848 :=
  checkedAppend combined_235357947067_170606_16384 combined_235357947067_186990_20480 rfl rfl rfl
private theorem combined_235357947067_137838_69632 : squarefreePairBlock 235357947067 485137 137838 69632 = 353752 :=
  checkedAppend combined_235357947067_137838_32768 combined_235357947067_170606_36864 rfl rfl rfl
private theorem combined_235357947067_68206_139264 : squarefreePairBlock 235357947067 485137 68206 139264 = 2097924 :=
  checkedAppend combined_235357947067_68206_69632 combined_235357947067_137838_69632 rfl rfl rfl
private theorem combined_235357947067_1_207469 : squarefreePairBlock 235357947067 485137 1 207469 = 4552382666640 :=
  checkedAppend combined_235357947067_1_68205 combined_235357947067_68206_139264 rfl rfl rfl
private theorem combined_235357947067_207470_8192 : squarefreePairBlock 235357947067 485137 207470 8192 = 19944 :=
  checkedAppend block_235357947067_67 block_235357947067_68 rfl rfl rfl
private theorem combined_235357947067_215662_8192 : squarefreePairBlock 235357947067 485137 215662 8192 = 15714 :=
  checkedAppend block_235357947067_69 block_235357947067_70 rfl rfl rfl
private theorem combined_235357947067_207470_16384 : squarefreePairBlock 235357947067 485137 207470 16384 = 35658 :=
  checkedAppend combined_235357947067_207470_8192 combined_235357947067_215662_8192 rfl rfl rfl
private theorem combined_235357947067_223854_8192 : squarefreePairBlock 235357947067 485137 223854 8192 = 14943 :=
  checkedAppend block_235357947067_71 block_235357947067_72 rfl rfl rfl
private theorem combined_235357947067_232046_8192 : squarefreePairBlock 235357947067 485137 232046 8192 = 14952 :=
  checkedAppend block_235357947067_73 block_235357947067_74 rfl rfl rfl
private theorem combined_235357947067_223854_16384 : squarefreePairBlock 235357947067 485137 223854 16384 = 29895 :=
  checkedAppend combined_235357947067_223854_8192 combined_235357947067_232046_8192 rfl rfl rfl
private theorem combined_235357947067_207470_32768 : squarefreePairBlock 235357947067 485137 207470 32768 = 65553 :=
  checkedAppend combined_235357947067_207470_16384 combined_235357947067_223854_16384 rfl rfl rfl
private theorem combined_235357947067_240238_8192 : squarefreePairBlock 235357947067 485137 240238 8192 = 11366 :=
  checkedAppend block_235357947067_75 block_235357947067_76 rfl rfl rfl
private theorem combined_235357947067_248430_8192 : squarefreePairBlock 235357947067 485137 248430 8192 = 9956 :=
  checkedAppend block_235357947067_77 block_235357947067_78 rfl rfl rfl
private theorem combined_235357947067_240238_16384 : squarefreePairBlock 235357947067 485137 240238 16384 = 21322 :=
  checkedAppend combined_235357947067_240238_8192 combined_235357947067_248430_8192 rfl rfl rfl
private theorem combined_235357947067_256622_8192 : squarefreePairBlock 235357947067 485137 256622 8192 = 9966 :=
  checkedAppend block_235357947067_79 block_235357947067_80 rfl rfl rfl
private theorem combined_235357947067_268910_8192 : squarefreePairBlock 235357947067 485137 268910 8192 = 9960 :=
  checkedAppend block_235357947067_82 block_235357947067_83 rfl rfl rfl
private theorem combined_235357947067_264814_12288 : squarefreePairBlock 235357947067 485137 264814 12288 = 14940 :=
  checkedAppend block_235357947067_81 combined_235357947067_268910_8192 rfl rfl rfl
private theorem combined_235357947067_256622_20480 : squarefreePairBlock 235357947067 485137 256622 20480 = 24906 :=
  checkedAppend combined_235357947067_256622_8192 combined_235357947067_264814_12288 rfl rfl rfl
private theorem combined_235357947067_240238_36864 : squarefreePairBlock 235357947067 485137 240238 36864 = 46228 :=
  checkedAppend combined_235357947067_240238_16384 combined_235357947067_256622_20480 rfl rfl rfl
private theorem combined_235357947067_207470_69632 : squarefreePairBlock 235357947067 485137 207470 69632 = 111781 :=
  checkedAppend combined_235357947067_207470_32768 combined_235357947067_240238_36864 rfl rfl rfl
private theorem combined_235357947067_277102_8192 : squarefreePairBlock 235357947067 485137 277102 8192 = 6812 :=
  checkedAppend block_235357947067_84 block_235357947067_85 rfl rfl rfl
private theorem combined_235357947067_285294_8192 : squarefreePairBlock 235357947067 485137 285294 8192 = 4976 :=
  checkedAppend block_235357947067_86 block_235357947067_87 rfl rfl rfl
private theorem combined_235357947067_277102_16384 : squarefreePairBlock 235357947067 485137 277102 16384 = 11788 :=
  checkedAppend combined_235357947067_277102_8192 combined_235357947067_285294_8192 rfl rfl rfl
private theorem combined_235357947067_293486_8192 : squarefreePairBlock 235357947067 485137 293486 8192 = 4977 :=
  checkedAppend block_235357947067_88 block_235357947067_89 rfl rfl rfl
private theorem combined_235357947067_301678_8192 : squarefreePairBlock 235357947067 485137 301678 8192 = 4988 :=
  checkedAppend block_235357947067_90 block_235357947067_91 rfl rfl rfl
private theorem combined_235357947067_293486_16384 : squarefreePairBlock 235357947067 485137 293486 16384 = 9965 :=
  checkedAppend combined_235357947067_293486_8192 combined_235357947067_301678_8192 rfl rfl rfl
private theorem combined_235357947067_277102_32768 : squarefreePairBlock 235357947067 485137 277102 32768 = 21753 :=
  checkedAppend combined_235357947067_277102_16384 combined_235357947067_293486_16384 rfl rfl rfl
private theorem combined_235357947067_309870_8192 : squarefreePairBlock 235357947067 485137 309870 8192 = 4984 :=
  checkedAppend block_235357947067_92 block_235357947067_93 rfl rfl rfl
private theorem combined_235357947067_318062_8192 : squarefreePairBlock 235357947067 485137 318062 8192 = 4978 :=
  checkedAppend block_235357947067_94 block_235357947067_95 rfl rfl rfl
private theorem combined_235357947067_309870_16384 : squarefreePairBlock 235357947067 485137 309870 16384 = 9962 :=
  checkedAppend combined_235357947067_309870_8192 combined_235357947067_318062_8192 rfl rfl rfl
private theorem combined_235357947067_326254_8192 : squarefreePairBlock 235357947067 485137 326254 8192 = 4979 :=
  checkedAppend block_235357947067_96 block_235357947067_97 rfl rfl rfl
private theorem combined_235357947067_338542_8192 : squarefreePairBlock 235357947067 485137 338542 8192 = 2741 :=
  checkedAppend block_235357947067_99 block_235357947067_100 rfl rfl rfl
private theorem combined_235357947067_334446_12288 : squarefreePairBlock 235357947067 485137 334446 12288 = 5234 :=
  checkedAppend block_235357947067_98 combined_235357947067_338542_8192 rfl rfl rfl
private theorem combined_235357947067_326254_20480 : squarefreePairBlock 235357947067 485137 326254 20480 = 10213 :=
  checkedAppend combined_235357947067_326254_8192 combined_235357947067_334446_12288 rfl rfl rfl
private theorem combined_235357947067_309870_36864 : squarefreePairBlock 235357947067 485137 309870 36864 = 20175 :=
  checkedAppend combined_235357947067_309870_16384 combined_235357947067_326254_20480 rfl rfl rfl
private theorem combined_235357947067_277102_69632 : squarefreePairBlock 235357947067 485137 277102 69632 = 41928 :=
  checkedAppend combined_235357947067_277102_32768 combined_235357947067_309870_36864 rfl rfl rfl
private theorem combined_235357947067_207470_139264 : squarefreePairBlock 235357947067 485137 207470 139264 = 153709 :=
  checkedAppend combined_235357947067_207470_69632 combined_235357947067_277102_69632 rfl rfl rfl
private theorem combined_235357947067_346734_8192 : squarefreePairBlock 235357947067 485137 346734 8192 = 0 :=
  checkedAppend block_235357947067_101 block_235357947067_102 rfl rfl rfl
private theorem combined_235357947067_354926_8192 : squarefreePairBlock 235357947067 485137 354926 8192 = 0 :=
  checkedAppend block_235357947067_103 block_235357947067_104 rfl rfl rfl
private theorem combined_235357947067_346734_16384 : squarefreePairBlock 235357947067 485137 346734 16384 = 0 :=
  checkedAppend combined_235357947067_346734_8192 combined_235357947067_354926_8192 rfl rfl rfl
private theorem combined_235357947067_363118_8192 : squarefreePairBlock 235357947067 485137 363118 8192 = 0 :=
  checkedAppend block_235357947067_105 block_235357947067_106 rfl rfl rfl
private theorem combined_235357947067_371310_8192 : squarefreePairBlock 235357947067 485137 371310 8192 = 0 :=
  checkedAppend block_235357947067_107 block_235357947067_108 rfl rfl rfl
private theorem combined_235357947067_363118_16384 : squarefreePairBlock 235357947067 485137 363118 16384 = 0 :=
  checkedAppend combined_235357947067_363118_8192 combined_235357947067_371310_8192 rfl rfl rfl
private theorem combined_235357947067_346734_32768 : squarefreePairBlock 235357947067 485137 346734 32768 = 0 :=
  checkedAppend combined_235357947067_346734_16384 combined_235357947067_363118_16384 rfl rfl rfl
private theorem combined_235357947067_379502_8192 : squarefreePairBlock 235357947067 485137 379502 8192 = 0 :=
  checkedAppend block_235357947067_109 block_235357947067_110 rfl rfl rfl
private theorem combined_235357947067_387694_8192 : squarefreePairBlock 235357947067 485137 387694 8192 = 0 :=
  checkedAppend block_235357947067_111 block_235357947067_112 rfl rfl rfl
private theorem combined_235357947067_379502_16384 : squarefreePairBlock 235357947067 485137 379502 16384 = 0 :=
  checkedAppend combined_235357947067_379502_8192 combined_235357947067_387694_8192 rfl rfl rfl
private theorem combined_235357947067_395886_8192 : squarefreePairBlock 235357947067 485137 395886 8192 = 0 :=
  checkedAppend block_235357947067_113 block_235357947067_114 rfl rfl rfl
private theorem combined_235357947067_408174_8192 : squarefreePairBlock 235357947067 485137 408174 8192 = 0 :=
  checkedAppend block_235357947067_116 block_235357947067_117 rfl rfl rfl
private theorem combined_235357947067_404078_12288 : squarefreePairBlock 235357947067 485137 404078 12288 = 0 :=
  checkedAppend block_235357947067_115 combined_235357947067_408174_8192 rfl rfl rfl
private theorem combined_235357947067_395886_20480 : squarefreePairBlock 235357947067 485137 395886 20480 = 0 :=
  checkedAppend combined_235357947067_395886_8192 combined_235357947067_404078_12288 rfl rfl rfl
private theorem combined_235357947067_379502_36864 : squarefreePairBlock 235357947067 485137 379502 36864 = 0 :=
  checkedAppend combined_235357947067_379502_16384 combined_235357947067_395886_20480 rfl rfl rfl
private theorem combined_235357947067_346734_69632 : squarefreePairBlock 235357947067 485137 346734 69632 = 0 :=
  checkedAppend combined_235357947067_346734_32768 combined_235357947067_379502_36864 rfl rfl rfl
private theorem combined_235357947067_416366_8192 : squarefreePairBlock 235357947067 485137 416366 8192 = 0 :=
  checkedAppend block_235357947067_118 block_235357947067_119 rfl rfl rfl
private theorem combined_235357947067_424558_8192 : squarefreePairBlock 235357947067 485137 424558 8192 = 0 :=
  checkedAppend block_235357947067_120 block_235357947067_121 rfl rfl rfl
private theorem combined_235357947067_416366_16384 : squarefreePairBlock 235357947067 485137 416366 16384 = 0 :=
  checkedAppend combined_235357947067_416366_8192 combined_235357947067_424558_8192 rfl rfl rfl
private theorem combined_235357947067_432750_8192 : squarefreePairBlock 235357947067 485137 432750 8192 = 0 :=
  checkedAppend block_235357947067_122 block_235357947067_123 rfl rfl rfl
private theorem combined_235357947067_440942_8192 : squarefreePairBlock 235357947067 485137 440942 8192 = 0 :=
  checkedAppend block_235357947067_124 block_235357947067_125 rfl rfl rfl
private theorem combined_235357947067_432750_16384 : squarefreePairBlock 235357947067 485137 432750 16384 = 0 :=
  checkedAppend combined_235357947067_432750_8192 combined_235357947067_440942_8192 rfl rfl rfl
private theorem combined_235357947067_416366_32768 : squarefreePairBlock 235357947067 485137 416366 32768 = 0 :=
  checkedAppend combined_235357947067_416366_16384 combined_235357947067_432750_16384 rfl rfl rfl
private theorem combined_235357947067_449134_8192 : squarefreePairBlock 235357947067 485137 449134 8192 = 0 :=
  checkedAppend block_235357947067_126 block_235357947067_127 rfl rfl rfl
private theorem combined_235357947067_457326_8192 : squarefreePairBlock 235357947067 485137 457326 8192 = 0 :=
  checkedAppend block_235357947067_128 block_235357947067_129 rfl rfl rfl
private theorem combined_235357947067_449134_16384 : squarefreePairBlock 235357947067 485137 449134 16384 = 0 :=
  checkedAppend combined_235357947067_449134_8192 combined_235357947067_457326_8192 rfl rfl rfl
private theorem combined_235357947067_465518_8192 : squarefreePairBlock 235357947067 485137 465518 8192 = 0 :=
  checkedAppend block_235357947067_130 block_235357947067_131 rfl rfl rfl
private theorem combined_235357947067_477806_7332 : squarefreePairBlock 235357947067 485137 477806 7332 = 0 :=
  checkedAppend block_235357947067_133 block_235357947067_134 rfl rfl rfl
private theorem combined_235357947067_473710_11428 : squarefreePairBlock 235357947067 485137 473710 11428 = 0 :=
  checkedAppend block_235357947067_132 combined_235357947067_477806_7332 rfl rfl rfl
private theorem combined_235357947067_465518_19620 : squarefreePairBlock 235357947067 485137 465518 19620 = 0 :=
  checkedAppend combined_235357947067_465518_8192 combined_235357947067_473710_11428 rfl rfl rfl
private theorem combined_235357947067_449134_36004 : squarefreePairBlock 235357947067 485137 449134 36004 = 0 :=
  checkedAppend combined_235357947067_449134_16384 combined_235357947067_465518_19620 rfl rfl rfl
private theorem combined_235357947067_416366_68772 : squarefreePairBlock 235357947067 485137 416366 68772 = 0 :=
  checkedAppend combined_235357947067_416366_32768 combined_235357947067_449134_36004 rfl rfl rfl
private theorem combined_235357947067_346734_138404 : squarefreePairBlock 235357947067 485137 346734 138404 = 0 :=
  checkedAppend combined_235357947067_346734_69632 combined_235357947067_416366_68772 rfl rfl rfl
private theorem combined_235357947067_207470_277668 : squarefreePairBlock 235357947067 485137 207470 277668 = 153709 :=
  checkedAppend combined_235357947067_207470_139264 combined_235357947067_346734_138404 rfl rfl rfl
private theorem combined_235357947067_1_485137 : squarefreePairBlock 235357947067 485137 1 485137 = 4552382820349 :=
  checkedAppend combined_235357947067_1_207469 combined_235357947067_207470_277668 rfl rfl rfl

private theorem total_235357947067 : squarefreePairBlock 235357947067 485137 1 485137 = 4552382820349 :=
  combined_235357947067_1_485137

theorem pair_count_235357947067_zmod_two :
    (∑ a ∈ Finset.Icc 1 (Nat.sqrt 235357947067), ∑ b ∈ Finset.Ioc a (235357947067 / a),
      if a.Coprime b then (1 : ZMod 2) else 0) = 1 := by
  have hsqrt : Nat.sqrt 235357947067 = 485137 := (Nat.eq_sqrt.mpr (by decide)).symm
  calc
    _ = (squarefreePairBlock 235357947067 (Nat.sqrt 235357947067) 1 (Nat.sqrt 235357947067) : ZMod 2) :=
      coprime_pair_count_eq_squarefreePairBlock 235357947067
    _ = (squarefreePairBlock 235357947067 485137 1 485137 : ZMod 2) := by rw [hsqrt]
    _ = ((4552382820349 : ℕ) : ZMod 2) := congrArg (fun k : ℕ => (k : ZMod 2)) total_235357947067
    _ = 1 := (ZMod.natCast_eq_natCast_iff' 4552382820349 1 2).mpr (by decide)

end OMA.S_mo_212985.TerminalParity
#print axioms OMA.S_mo_212985.TerminalParity.pair_count_35872267_zmod_two
#print axioms OMA.S_mo_212985.TerminalParity.pair_count_235357947067_zmod_two
