import upper248_RankWindow

namespace OMA.S_mo_212985.UpperRankWindow

open Progress

private theorem wheel_2 : (2 : ℕ).totient = 1 := Nat.totient_two

private theorem wheel_6 : (6 : ℕ).totient = 2 := by
  change (2 * 3 : ℕ).totient = 2
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 3), wheel_2,
    Nat.totient_prime (by decide : Nat.Prime 3)]

private theorem wheel_30 : (30 : ℕ).totient = 8 := by
  change (6 * 5 : ℕ).totient = 8
  rw [Nat.totient_mul (by decide : Nat.Coprime 6 5), wheel_6,
    Nat.totient_prime (by decide : Nat.Prime 5)]

private theorem wheel_210 : (210 : ℕ).totient = 48 := by
  change (30 * 7 : ℕ).totient = 48
  rw [Nat.totient_mul (by decide : Nat.Coprime 30 7), wheel_30,
    Nat.totient_prime (by decide : Nat.Prime 7)]

private theorem wheel_2310 : (2310 : ℕ).totient = 480 := by
  change (210 * 11 : ℕ).totient = 480
  rw [Nat.totient_mul (by decide : Nat.Coprime 210 11), wheel_210,
    Nat.totient_prime (by decide : Nat.Prime 11)]

private theorem wheel_30030 : (30030 : ℕ).totient = 5760 := by
  change (2310 * 13 : ℕ).totient = 5760
  rw [Nat.totient_mul (by decide : Nat.Coprime 2310 13), wheel_2310,
    Nat.totient_prime (by decide : Nat.Prime 13)]

private theorem wheel_510510 : (510510 : ℕ).totient = 92160 := by
  change (30030 * 17 : ℕ).totient = 92160
  rw [Nat.totient_mul (by decide : Nat.Coprime 30030 17), wheel_30030,
    Nat.totient_prime (by decide : Nat.Prime 17)]

private theorem wheel_9699690 : (9699690 : ℕ).totient = 1658880 := by
  change (510510 * 19 : ℕ).totient = 1658880
  rw [Nat.totient_mul (by decide : Nat.Coprime 510510 19), wheel_510510,
    Nat.totient_prime (by decide : Nat.Prime 19)]

private def cert_15 :
    RankCertificate 1000000000000000 25440 (53 * 2310 : ℕ)
      (2 * (171419943512462 : ℤ) + 1) 89227279295413 where
  num := 29804
  den := 5109
  height := 148408
  bin := 2659
  den_nonneg := by decide
  height_bound := by decide
  lower := by decide
  upper := by decide

/-- The supplied value of `P(10^15)` is the sole prime-sum anchor. -/
theorem decimal_15 {x : ℕ}
    (anchor : primes (1000000000000000 : ℤ) = 14692398516908006398225702366)
    (lo : 1000000000000000 ≤ x) (hi : x ≤ 1000000000122429) :
    primes (x : ℤ) ∉ integerSums :=
  no_triangle_in_window (A := 1000000000000000) (M := 2310) (cycles := 53)
    (K := 25440) (t0 := 171419943512462) (delta := 89227279295413)
    (by decide) (by decide)
    (by simpa only [wheel_2310] using (show 53 * 480 ≤ 25440 by decide))
    (by decide) anchor (by decide) (by decide) cert_15 lo (by omega)

#print axioms decimal_15

private def cert_16 :
    RankCertificate 10000000000000000 26880 (56 * 2310 : ℕ)
      (2 * (1658982130291553 : ℤ) + 1) 1402678176144871 where
  num := 193679
  den := 32131
  height := 162028
  bin := 27166
  den_nonneg := by decide
  height_bound := by decide
  lower := by decide
  upper := by decide

/-- The supplied value of `P(10^16)` is the sole prime-sum anchor. -/
theorem decimal_16 {x : ℕ}
    (anchor : primes (10000000000000000 : ℤ) = 1376110854313351899159632866552)
    (lo : 10000000000000000 ≤ x) (hi : x ≤ 10000000000129359) :
    primes (x : ℤ) ∉ integerSums :=
  no_triangle_in_window (A := 10000000000000000) (M := 2310) (cycles := 56)
    (K := 26880) (t0 := 1658982130291553) (delta := 1402678176144871)
    (by decide) (by decide)
    (by simpa only [wheel_2310] using (show 56 * 480 ≤ 26880 by decide))
    (by decide) anchor (by decide) (by decide) cert_16 lo (by omega)

#print axioms decimal_16

private def cert_17 :
    RankCertificate 100000000000000000 51840 (108 * 2310 : ℕ)
      (2 * (16087798250641339 : ℤ) + 1) 7230290498134220 where
  num := 588850
  den := 94733
  height := 322233
  bin := 42575
  den_nonneg := by decide
  height_bound := by decide
  lower := by decide
  upper := by decide

/-- The supplied value of `P(10^17)` is the sole prime-sum anchor. -/
theorem decimal_17 {x : ℕ}
    (anchor : primes (100000000000000000 : ℤ) = 129408626276669278966252031311350)
    (lo : 100000000000000000 ≤ x) (hi : x ≤ 100000000000249479) :
    primes (x : ℤ) ∉ integerSums :=
  no_triangle_in_window (A := 100000000000000000) (M := 2310) (cycles := 108)
    (K := 51840) (t0 := 16087798250641339) (delta := 7230290498134220)
    (by decide) (by decide)
    (by simpa only [wheel_2310] using (show 108 * 480 ≤ 51840 by decide))
    (by decide) anchor (by decide) (by decide) cert_17 lo (by omega)

#print axioms decimal_17

private def cert_18 :
    RankCertificate 1000000000000000000 56640 (118 * 2310 : ℕ)
      (2 * (156287646939540467 : ℤ) + 1) 142197926698837409 where
  num := 4533071
  den := 708463
  height := 362410
  bin := 644593
  den_nonneg := by decide
  height_bound := by decide
  lower := by decide
  upper := by decide

/-- The supplied value of `P(10^18)` is the sole prime-sum anchor. -/
theorem decimal_18 {x : ℕ}
    (anchor : primes (1000000000000000000 : ℤ) = 12212914292949226570880576733896687)
    (lo : 1000000000000000000 ≤ x) (hi : x ≤ 1000000000000272579) :
    primes (x : ℤ) ∉ integerSums :=
  no_triangle_in_window (A := 1000000000000000000) (M := 2310) (cycles := 118)
    (K := 56640) (t0 := 156287646939540467) (delta := 142197926698837409)
    (by decide) (by decide)
    (by simpa only [wheel_2310] using (show 118 * 480 ≤ 56640 by decide))
    (by decide) anchor (by decide) (by decide) cert_18 lo (by omega)

#print axioms decimal_18

private def cert_19 :
    RankCertificate 10000000000000000000 2937600 (510 * 30030 : ℕ)
      (2 * (1520691461506487240 : ℤ) + 1) 419546381051327706 where
  num := 19090
  den := 2903
  height := 19317529
  bin := 800
  den_nonneg := by decide
  height_bound := by decide
  lower := by decide
  upper := by decide

/-- The supplied value of `P(10^19)` is the sole prime-sum anchor. -/
theorem decimal_19 {x : ℕ}
    (anchor : primes (10000000000000000000 : ℤ) = 1156251260549368082781614413945980126)
    (lo : 10000000000000000000 ≤ x) (hi : x ≤ 10000000000015315299) :
    primes (x : ℤ) ∉ integerSums :=
  no_triangle_in_window (A := 10000000000000000000) (M := 30030) (cycles := 510)
    (K := 2937600) (t0 := 1520691461506487240) (delta := 419546381051327706)
    (by decide) (by decide)
    (by simpa only [wheel_30030] using (show 510 * 5760 ≤ 2937600 by decide))
    (by decide) anchor (by decide) (by decide) cert_19 lo (by omega)

#print axioms decimal_19

private def cert_20 :
    RankCertificate 100000000000000000000 921600 (10 * 510510 : ℕ)
      (2 * (14817483827091808108 : ℤ) + 1) 1095413451810659655 where
  num := 1995467
  den := 295678
  height := 6219680
  bin := 21858
  den_nonneg := by decide
  height_bound := by decide
  lower := by decide
  upper := by decide

/-- The supplied value of `P(10^20)` is the sole prime-sum anchor. -/
theorem decimal_20 {x : ℕ}
    (anchor : primes (100000000000000000000 : ℤ) = 109778913483063648128485839045703833541)
    (lo : 100000000000000000000 ≤ x) (hi : x ≤ 100000000000005105099) :
    primes (x : ℤ) ∉ integerSums :=
  no_triangle_in_window (A := 100000000000000000000) (M := 510510) (cycles := 10)
    (K := 921600) (t0 := 14817483827091808108) (delta := 1095413451810659655)
    (by decide) (by decide)
    (by simpa only [wheel_510510] using (show 10 * 92160 ≤ 921600 by decide))
    (by decide) anchor (by decide) (by decide) cert_20 lo (by omega)

#print axioms decimal_20

private def cert_21 :
    RankCertificate 1000000000000000000000 921600 (10 * 510510 : ℕ)
      (2 * (144565212704375770140 : ℤ) + 1) 123018186552159957095 where
  num := 17857249
  den := 2581537
  height := 6374979
  bin := 2196766
  den_nonneg := by decide
  height_bound := by decide
  lower := by decide
  upper := by decide

/-- The supplied value of `P(10^21)` is the sole prime-sum anchor. -/
theorem decimal_21 {x : ℕ}
    (anchor : primes (1000000000000000000000 : ℤ) = 10449550362130704786220283253063405651965)
    (lo : 1000000000000000000000 ≤ x) (hi : x ≤ 1000000000000005105099) :
    primes (x : ℤ) ∉ integerSums :=
  no_triangle_in_window (A := 1000000000000000000000) (M := 510510) (cycles := 10)
    (K := 921600) (t0 := 144565212704375770140) (delta := 123018186552159957095)
    (by decide) (by decide)
    (by simpa only [wheel_510510] using (show 10 * 92160 ≤ 921600 by decide))
    (by decide) anchor (by decide) (by decide) cert_21 lo (by omega)

#print axioms decimal_21

private def cert_22 :
    RankCertificate 10000000000000000000000 1751040 (19 * 510510 : ℕ)
      (2 * (1412071885396249696381 : ℤ) + 1) 604676285079411271442 where
  num := 2488294
  den := 351365
  height := 12400503
  bin := 150461
  den_nonneg := by decide
  height_bound := by decide
  lower := by decide
  upper := by decide

/-- The supplied value of `P(10^22)` is the sole prime-sum anchor. -/
theorem decimal_22 {x : ℕ}
    (anchor : primes (10000000000000000000000 : ℤ) = 996973504763259668279213971353794878368213)
    (lo : 10000000000000000000000 ≤ x) (hi : x ≤ 10000000000000009699689) :
    primes (x : ℤ) ∉ integerSums :=
  no_triangle_in_window (A := 10000000000000000000000) (M := 510510) (cycles := 19)
    (K := 1751040) (t0 := 1412071885396249696381) (delta := 604676285079411271442)
    (by decide) (by decide)
    (by simpa only [wheel_510510] using (show 19 * 92160 ≤ 1751040 by decide))
    (by decide) anchor (by decide) (by decide) cert_22 lo (by omega)

#print axioms decimal_22

private def cert_23 :
    RankCertificate 100000000000000000000000 5253120 (57 * 510510 : ℕ)
      (2 * (13807282869353289559159 : ℤ) + 1) 2751767492128630336430 where
  num := 17952924
  den := 2478811
  height := 38046009
  bin := 494022
  den_nonneg := by decide
  height_bound := by decide
  lower := by decide
  upper := by decide

/-- The supplied value of `P(10^23)` is the sole prime-sum anchor. -/
theorem decimal_23 {x : ℕ}
    (anchor : primes (100000000000000000000000 : ℤ) = 95320530117168404458544684912403185555509650)
    (lo : 100000000000000000000000 ≤ x) (hi : x ≤ 100000000000000029099069) :
    primes (x : ℤ) ∉ integerSums :=
  no_triangle_in_window (A := 100000000000000000000000) (M := 510510) (cycles := 57)
    (K := 5253120) (t0 := 13807282869353289559159) (delta := 2751767492128630336430)
    (by decide) (by decide)
    (by simpa only [wheel_510510] using (show 57 * 92160 ≤ 5253120 by decide))
    (by decide) anchor (by decide) (by decide) cert_23 lo (by omega)

#print axioms decimal_23

private def cert_24 :
    RankCertificate 1000000000000000000000000 21473280 (233 * 510510 : ℕ)
      (2 * (135138355111766412489914 : ℤ) + 1) 44983848022162671033544 where
  num := 12262973
  den := 1657198
  height := 158898487
  bin := 551635
  den_nonneg := by decide
  height_bound := by decide
  lower := by decide
  upper := by decide

/-- The supplied value of `P(10^24)` is the sole prime-sum anchor. -/
theorem decimal_24 {x : ℕ}
    (anchor : primes (1000000000000000000000000 : ℤ) = 9131187511156941634384410084928380134453142199)
    (lo : 1000000000000000000000000 ≤ x) (hi : x ≤ 1000000000000000118948829) :
    primes (x : ℤ) ∉ integerSums :=
  no_triangle_in_window (A := 1000000000000000000000000) (M := 510510) (cycles := 233)
    (K := 21473280) (t0 := 135138355111766412489914) (delta := 44983848022162671033544)
    (by decide) (by decide)
    (by simpa only [wheel_510510] using (show 233 * 92160 ≤ 21473280 by decide))
    (by decide) anchor (by decide) (by decide) cert_24 lo (by omega)

#print axioms decimal_24

private def cert_25 :
    RankCertificate 10000000000000000000000000 28200960 (17 * 9699690 : ℕ)
      (2 * (1323833850413731568806254 : ℤ) + 1) 1110975238284887040195468 where
  num := 224225608
  den := 29683745
  height := 213024921
  bin := 24910909
  den_nonneg := by decide
  height_bound := by decide
  lower := by decide
  upper := by decide

/-- The supplied value of `P(10^25)` is the sole prime-sum anchor. -/
theorem decimal_25 {x : ℕ}
    (anchor : primes (10000000000000000000000000 : ℤ) = 876268031750623105684911815303505535704119354853)
    (lo : 10000000000000000000000000 ≤ x) (hi : x ≤ 10000000000000000164894729) :
    primes (x : ℤ) ∉ integerSums :=
  no_triangle_in_window (A := 10000000000000000000000000) (M := 9699690) (cycles := 17)
    (K := 28200960) (t0 := 1323833850413731568806254) (delta := 1110975238284887040195468)
    (by decide) (by decide)
    (by simpa only [wheel_9699690] using (show 17 * 1658880 ≤ 28200960 by decide))
    (by decide) anchor (by decide) (by decide) cert_25 lo (by omega)

#print axioms decimal_25

private def cert_26 :
    RankCertificate 100000000000000000000000000 82944000 (50 * 9699690 : ℕ)
      (2 * (12979033202146364995414491 : ℤ) + 1) 5257781991686867161335994 where
  num := 197271373
  den := 25603917
  height := 639061468
  bin := 10372098
  den_nonneg := by decide
  height_bound := by decide
  lower := by decide
  upper := by decide

/-- The supplied value of `P(10^26)` is the sole prime-sum anchor. -/
theorem decimal_26 {x : ℕ}
    (anchor : primes (100000000000000000000000000 : ℤ) = 84227651431208862537105979544170116745778105437780)
    (lo : 100000000000000000000000000 ≤ x) (hi : x ≤ 100000000000000000484984499) :
    primes (x : ℤ) ∉ integerSums :=
  no_triangle_in_window (A := 100000000000000000000000000) (M := 9699690) (cycles := 50)
    (K := 82944000) (t0 := 12979033202146364995414491) (delta := 5257781991686867161335994)
    (by decide) (by decide)
    (by simpa only [wheel_9699690] using (show 50 * 1658880 ≤ 82944000 by decide))
    (by decide) anchor (by decide) (by decide) cert_26 lo (by omega)

#print axioms decimal_26

end OMA.S_mo_212985.UpperRankWindow
