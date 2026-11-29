import Mathlib.NumberTheory.LucasPrimality

set_option maxRecDepth 12000
set_option maxHeartbeats 0

namespace OMA.S_mo_212985.FifthPrimality

private theorem doublePower {e v w : ℕ} (prior : (3 : ZMod 1865955979) ^ e = (v : ZMod 1865955979))
    (arithmetic : (v : ZMod 1865955979) * v = (w : ZMod 1865955979)) :
    (3 : ZMod 1865955979) ^ (e+e) = (w : ZMod 1865955979) := by
  rw [pow_add, prior]
  exact arithmetic

private theorem doublePlusOnePower {e v w : ℕ} (prior : (3 : ZMod 1865955979) ^ e = (v : ZMod 1865955979))
    (arithmetic : (v : ZMod 1865955979) * v * 3 = (w : ZMod 1865955979)) :
    (3 : ZMod 1865955979) ^ (e+e+1) = (w : ZMod 1865955979) := by
  rw [pow_succ, pow_add, prior]
  exact arithmetic

private theorem power0 : (3 : ZMod 1865955979) ^ (0 : ℕ) = ((1 : ℕ) : ZMod 1865955979) := rfl
private theorem power1 : (3 : ZMod 1865955979) ^ (1 : ℕ) = ((3 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 0) (v := 1) (w := 3) power0 (by decide)
private theorem power3 : (3 : ZMod 1865955979) ^ (3 : ℕ) = ((27 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 1) (v := 3) (w := 27) power1 (by decide)
private theorem power6 : (3 : ZMod 1865955979) ^ (6 : ℕ) = ((729 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 3) (v := 27) (w := 729) power3 (by decide)
private theorem power13 : (3 : ZMod 1865955979) ^ (13 : ℕ) = ((1594323 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 6) (v := 729) (w := 1594323) power6 (by decide)
private theorem power27 : (3 : ZMod 1865955979) ^ (27 : ℕ) = ((1301354793 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 13) (v := 1594323) (w := 1301354793) power13 (by decide)
private theorem power55 : (3 : ZMod 1865955979) ^ (55 : ℕ) = ((1147096773 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 27) (v := 1301354793) (w := 1147096773) power27 (by decide)
private theorem power111 : (3 : ZMod 1865955979) ^ (111 : ℕ) = ((490255248 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 55) (v := 1147096773) (w := 490255248) power55 (by decide)
private theorem power222 : (3 : ZMod 1865955979) ^ (222 : ℕ) = ((1172031184 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 111) (v := 490255248) (w := 1172031184) power111 (by decide)
private theorem power444 : (3 : ZMod 1865955979) ^ (444 : ℕ) = ((192322024 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 222) (v := 1172031184) (w := 192322024) power222 (by decide)
private theorem power889 : (3 : ZMod 1865955979) ^ (889 : ℕ) = ((858446104 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 444) (v := 192322024) (w := 858446104) power444 (by decide)
private theorem power1779 : (3 : ZMod 1865955979) ^ (1779 : ℕ) = ((1411183037 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 889) (v := 858446104) (w := 1411183037) power889 (by decide)
private theorem power3559 : (3 : ZMod 1865955979) ^ (3559 : ℕ) = ((1600450568 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 1779) (v := 1411183037) (w := 1600450568) power1779 (by decide)
private theorem power7118 : (3 : ZMod 1865955979) ^ (7118 : ℕ) = ((824092597 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 3559) (v := 1600450568) (w := 824092597) power3559 (by decide)
private theorem power14236 : (3 : ZMod 1865955979) ^ (14236 : ℕ) = ((511771174 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 7118) (v := 824092597) (w := 511771174) power7118 (by decide)
private theorem power28472 : (3 : ZMod 1865955979) ^ (28472 : ℕ) = ((1572845001 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 14236) (v := 511771174) (w := 1572845001) power14236 (by decide)
private theorem power56944 : (3 : ZMod 1865955979) ^ (56944 : ℕ) = ((353101615 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 28472) (v := 1572845001) (w := 353101615) power28472 (by decide)
private theorem power113888 : (3 : ZMod 1865955979) ^ (113888 : ℕ) = ((1473512883 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 56944) (v := 353101615) (w := 1473512883) power56944 (by decide)
private theorem power227777 : (3 : ZMod 1865955979) ^ (227777 : ℕ) = ((87182317 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 113888) (v := 1473512883) (w := 87182317) power113888 (by decide)
private theorem power455555 : (3 : ZMod 1865955979) ^ (455555 : ℕ) = ((1637820680 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 227777) (v := 87182317) (w := 1637820680) power227777 (by decide)
private theorem power911111 : (3 : ZMod 1865955979) ^ (911111 : ℕ) = ((787934079 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 455555) (v := 1637820680) (w := 787934079) power455555 (by decide)
private theorem power1822222 : (3 : ZMod 1865955979) ^ (1822222 : ℕ) = ((826737673 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 911111) (v := 787934079) (w := 826737673) power911111 (by decide)
private theorem power3644445 : (3 : ZMod 1865955979) ^ (3644445 : ℕ) = ((1679080999 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 1822222) (v := 826737673) (w := 1679080999) power1822222 (by decide)
private theorem power7288890 : (3 : ZMod 1865955979) ^ (7288890 : ℕ) = ((76057438 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 3644445) (v := 1679080999) (w := 76057438) power3644445 (by decide)
private theorem power14577781 : (3 : ZMod 1865955979) ^ (14577781 : ℕ) = ((1195776646 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 7288890) (v := 76057438) (w := 1195776646) power7288890 (by decide)
private theorem power29155562 : (3 : ZMod 1865955979) ^ (29155562 : ℕ) = ((304706166 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 14577781) (v := 1195776646) (w := 304706166) power14577781 (by decide)
private theorem power58311124 : (3 : ZMod 1865955979) ^ (58311124 : ℕ) = ((1846093146 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 29155562) (v := 304706166) (w := 1846093146) power29155562 (by decide)
private theorem power116622248 : (3 : ZMod 1865955979) ^ (116622248 : ℕ) = ((454066 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 58311124) (v := 1846093146) (w := 454066) power58311124 (by decide)
private theorem power233244497 : (3 : ZMod 1865955979) ^ (233244497 : ℕ) = ((896368019 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 116622248) (v := 454066) (w := 896368019) power116622248 (by decide)
private theorem power466488994 : (3 : ZMod 1865955979) ^ (466488994 : ℕ) = ((350167871 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 233244497) (v := 896368019) (w := 350167871) power233244497 (by decide)
private theorem power932977989 : (3 : ZMod 1865955979) ^ (932977989 : ℕ) = ((1865955978 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 466488994) (v := 350167871) (w := 1865955978) power466488994 (by decide)
private theorem power1865955978 : (3 : ZMod 1865955979) ^ (1865955978 : ℕ) = ((1 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 932977989) (v := 1865955978) (w := 1) power932977989 (by decide)
private theorem power2 : (3 : ZMod 1865955979) ^ (2 : ℕ) = ((9 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 1) (v := 3) (w := 9) power1 (by decide)
private theorem power4 : (3 : ZMod 1865955979) ^ (4 : ℕ) = ((81 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 2) (v := 9) (w := 81) power2 (by decide)
private theorem power9 : (3 : ZMod 1865955979) ^ (9 : ℕ) = ((19683 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 4) (v := 81) (w := 19683) power4 (by decide)
private theorem power18 : (3 : ZMod 1865955979) ^ (18 : ℕ) = ((387420489 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 9) (v := 19683) (w := 387420489) power9 (by decide)
private theorem power37 : (3 : ZMod 1865955979) ^ (37 : ℕ) = ((1766000658 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 18) (v := 387420489) (w := 1766000658) power18 (by decide)
private theorem power74 : (3 : ZMod 1865955979) ^ (74 : ℕ) = ((832035336 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 37) (v := 1766000658) (w := 832035336) power37 (by decide)
private theorem power148 : (3 : ZMod 1865955979) ^ (148 : ℕ) = ((1411408673 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 74) (v := 832035336) (w := 1411408673) power74 (by decide)
private theorem power296 : (3 : ZMod 1865955979) ^ (296 : ℕ) = ((693574024 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 148) (v := 1411408673) (w := 693574024) power148 (by decide)
private theorem power593 : (3 : ZMod 1865955979) ^ (593 : ℕ) = ((96475540 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 296) (v := 693574024) (w := 96475540) power296 (by decide)
private theorem power1186 : (3 : ZMod 1865955979) ^ (1186 : ℕ) = ((1448341175 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 593) (v := 96475540) (w := 1448341175) power593 (by decide)
private theorem power2372 : (3 : ZMod 1865955979) ^ (2372 : ℕ) = ((351665590 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 1186) (v := 1448341175) (w := 351665590) power1186 (by decide)
private theorem power4745 : (3 : ZMod 1865955979) ^ (4745 : ℕ) = ((983176166 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 2372) (v := 351665590) (w := 983176166) power2372 (by decide)
private theorem power9490 : (3 : ZMod 1865955979) ^ (9490 : ℕ) = ((1396001324 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 4745) (v := 983176166) (w := 1396001324) power4745 (by decide)
private theorem power18981 : (3 : ZMod 1865955979) ^ (18981 : ℕ) = ((1609306541 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 9490) (v := 1396001324) (w := 1609306541) power9490 (by decide)
private theorem power37962 : (3 : ZMod 1865955979) ^ (37962 : ℕ) = ((1295215572 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 18981) (v := 1609306541) (w := 1295215572) power18981 (by decide)
private theorem power75925 : (3 : ZMod 1865955979) ^ (75925 : ℕ) = ((662480846 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 37962) (v := 1295215572) (w := 662480846) power37962 (by decide)
private theorem power151851 : (3 : ZMod 1865955979) ^ (151851 : ℕ) = ((604186090 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 75925) (v := 662480846) (w := 604186090) power75925 (by decide)
private theorem power303703 : (3 : ZMod 1865955979) ^ (303703 : ℕ) = ((80568731 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 151851) (v := 604186090) (w := 80568731) power151851 (by decide)
private theorem power607407 : (3 : ZMod 1865955979) ^ (607407 : ℕ) = ((1235904575 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 303703) (v := 80568731) (w := 1235904575) power303703 (by decide)
private theorem power1214815 : (3 : ZMod 1865955979) ^ (1214815 : ℕ) = ((1477473412 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 607407) (v := 1235904575) (w := 1477473412) power607407 (by decide)
private theorem power2429630 : (3 : ZMod 1865955979) ^ (2429630 : ℕ) = ((551747568 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 1214815) (v := 1477473412) (w := 551747568) power1214815 (by decide)
private theorem power4859260 : (3 : ZMod 1865955979) ^ (4859260 : ℕ) = ((1186076522 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 2429630) (v := 551747568) (w := 1186076522) power2429630 (by decide)
private theorem power9718520 : (3 : ZMod 1865955979) ^ (9718520 : ℕ) = ((1755159271 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 4859260) (v := 1186076522) (w := 1755159271) power4859260 (by decide)
private theorem power19437041 : (3 : ZMod 1865955979) ^ (19437041 : ℕ) = ((242245568 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 9718520) (v := 1755159271) (w := 242245568) power9718520 (by decide)
private theorem power38874082 : (3 : ZMod 1865955979) ^ (38874082 : ℕ) = ((1009032853 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 19437041) (v := 242245568) (w := 1009032853) power19437041 (by decide)
private theorem power77748165 : (3 : ZMod 1865955979) ^ (77748165 : ℕ) = ((1442193786 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 38874082) (v := 1009032853) (w := 1442193786) power38874082 (by decide)
private theorem power155496331 : (3 : ZMod 1865955979) ^ (155496331 : ℕ) = ((175083935 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 77748165) (v := 1442193786) (w := 175083935) power77748165 (by decide)
private theorem power310992663 : (3 : ZMod 1865955979) ^ (310992663 : ℕ) = ((1340704173 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 155496331) (v := 175083935) (w := 1340704173) power155496331 (by decide)
private theorem power621985326 : (3 : ZMod 1865955979) ^ (621985326 : ℕ) = ((1340704172 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 310992663) (v := 1340704173) (w := 1340704172) power310992663 (by decide)
private theorem power36 : (3 : ZMod 1865955979) ^ (36 : ℕ) = ((588666886 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 18) (v := 387420489) (w := 588666886) power18 (by decide)
private theorem power73 : (3 : ZMod 1865955979) ^ (73 : ℕ) = ((277345112 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 36) (v := 588666886) (w := 277345112) power36 (by decide)
private theorem power146 : (3 : ZMod 1865955979) ^ (146 : ℕ) = ((364151628 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 73) (v := 277345112) (w := 364151628) power73 (by decide)
private theorem power292 : (3 : ZMod 1865955979) ^ (292 : ℕ) = ((1782372647 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 146) (v := 364151628) (w := 1782372647) power146 (by decide)
private theorem power585 : (3 : ZMod 1865955979) ^ (585 : ℕ) = ((1846915806 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 292) (v := 1782372647) (w := 1846915806) power292 (by decide)
private theorem power1171 : (3 : ZMod 1865955979) ^ (1171 : ℕ) = ((925513763 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 585) (v := 1846915806) (w := 925513763) power585 (by decide)
private theorem power2342 : (3 : ZMod 1865955979) ^ (2342 : ℕ) = ((1430111315 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 1171) (v := 925513763) (w := 1430111315) power1171 (by decide)
private theorem power4684 : (3 : ZMod 1865955979) ^ (4684 : ℕ) = ((1522543246 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 2342) (v := 1430111315) (w := 1522543246) power2342 (by decide)
private theorem power9368 : (3 : ZMod 1865955979) ^ (9368 : ℕ) = ((527425032 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 4684) (v := 1522543246) (w := 527425032) power4684 (by decide)
private theorem power18737 : (3 : ZMod 1865955979) ^ (18737 : ℕ) = ((1336250150 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 9368) (v := 527425032) (w := 1336250150) power9368 (by decide)
private theorem power37475 : (3 : ZMod 1865955979) ^ (37475 : ℕ) = ((311024461 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 18737) (v := 1336250150) (w := 311024461) power18737 (by decide)
private theorem power74950 : (3 : ZMod 1865955979) ^ (74950 : ℕ) = ((648277431 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 37475) (v := 311024461) (w := 648277431) power37475 (by decide)
private theorem power149900 : (3 : ZMod 1865955979) ^ (149900 : ℕ) = ((1312758299 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 74950) (v := 648277431) (w := 1312758299) power74950 (by decide)
private theorem power299800 : (3 : ZMod 1865955979) ^ (299800 : ℕ) = ((1016332977 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 149900) (v := 1312758299) (w := 1016332977) power149900 (by decide)
private theorem power599600 : (3 : ZMod 1865955979) ^ (599600 : ℕ) = ((1249725520 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 299800) (v := 1016332977) (w := 1249725520) power299800 (by decide)
private theorem power1199200 : (3 : ZMod 1865955979) ^ (1199200 : ℕ) = ((1303980533 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 599600) (v := 1249725520) (w := 1303980533) power599600 (by decide)
private theorem power2398401 : (3 : ZMod 1865955979) ^ (2398401 : ℕ) = ((1746675917 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 1199200) (v := 1303980533) (w := 1746675917) power1199200 (by decide)
private theorem power4796802 : (3 : ZMod 1865955979) ^ (4796802 : ℕ) = ((1714534786 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 2398401) (v := 1746675917) (w := 1714534786) power2398401 (by decide)
private theorem power54 : (3 : ZMod 1865955979) ^ (54 : ℕ) = ((382365591 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 27) (v := 1301354793) (w := 382365591) power27 (by decide)
private theorem power109 : (3 : ZMod 1865955979) ^ (109 : ℕ) = ((1298443458 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 54) (v := 382365591) (w := 1298443458) power54 (by decide)
private theorem power218 : (3 : ZMod 1865955979) ^ (218 : ℕ) = ((1442732122 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 109) (v := 1298443458) (w := 1442732122) power109 (by decide)
private theorem power437 : (3 : ZMod 1865955979) ^ (437 : ℕ) = ((339662918 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 218) (v := 1442732122) (w := 339662918) power218 (by decide)
private theorem power875 : (3 : ZMod 1865955979) ^ (875 : ℕ) = ((921970986 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 437) (v := 339662918) (w := 921970986) power437 (by decide)
private theorem power1750 : (3 : ZMod 1865955979) ^ (1750 : ℕ) = ((1802733495 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 875) (v := 921970986) (w := 1802733495) power875 (by decide)
private theorem power3501 : (3 : ZMod 1865955979) ^ (3501 : ℕ) = ((428819677 : ℕ) : ZMod 1865955979) :=
  doublePlusOnePower (e := 1750) (v := 1802733495) (w := 428819677) power1750 (by decide)
private theorem power7002 : (3 : ZMod 1865955979) ^ (7002 : ℕ) = ((1595873274 : ℕ) : ZMod 1865955979) :=
  doublePower (e := 3501) (v := 428819677) (w := 1595873274) power3501 (by decide)

private theorem largest_factor_prime : (266489 : ℕ).Prime := by
  have root : (266489 : ℕ).sqrt = 516 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have checks : ((List.range 517).all fun d => if d < 2 then true else decide (266489 % d ≠ 0)) = true := by
    decide +kernel
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, fun d hd hroot dvd => ?_⟩
  rw [root] at hroot
  have check := List.all_eq_true.mp checks d (List.mem_range.mpr (Nat.lt_succ_of_le hroot))
  simp only [if_neg (Nat.not_lt.mpr hd), decide_eq_true_eq] at check
  exact check (Nat.dvd_iff_mod_eq_zero.mp dvd)

private theorem prime_divisor {q : ℕ} (prime : q.Prime) (divides : q ∣ 1865955978) :
    q = 2 ∨ q = 3 ∨ q = 389 ∨ q = 266489 := by
  have d : q ∣ 2 * (3 * (3 * (389 * 266489))) := divides
  rcases prime.dvd_mul.mp d with two | d
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp two)
  rcases prime.dvd_mul.mp d with three | d
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp three))
  rcases prime.dvd_mul.mp d with three | d
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp three))
  rcases prime.dvd_mul.mp d with low | high
  · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp low)))
  · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq prime largest_factor_prime).mp high)))

theorem terminal_prime : (1865955979 : ℕ).Prime := by
  apply lucas_primality 1865955979 (3 : ZMod 1865955979)
  · exact power1865955978
  · intro q prime divides
    rcases prime_divisor prime divides with rfl | rfl | rfl | rfl
    · change (3 : ZMod 1865955979) ^ (932977989 : ℕ) ≠ 1
      rw [power932977989]
      decide
    · change (3 : ZMod 1865955979) ^ (621985326 : ℕ) ≠ 1
      rw [power621985326]
      decide
    · change (3 : ZMod 1865955979) ^ (4796802 : ℕ) ≠ 1
      rw [power4796802]
      decide
    · change (3 : ZMod 1865955979) ^ (7002 : ℕ) ≠ 1
      rw [power7002]
      decide

#print axioms terminal_prime

end OMA.S_mo_212985.FifthPrimality
