# All prime and nonprime prefix overlaps through the ratio 5.1

Let \(P_i\) be the sum of the first \(i\) primes and \(C_j\) the sum of the first \(j\) positive nonprimes, including 1. There are exactly **13** positive overlaps \(P_i=C_j\) with

\[
\frac{j}{i}\le \frac{508175602622}{99625495641}=5.1008589653918\ldots .
\]

They are the 13 positive terms recorded in A154587, and 28 is the only triangular term among them. Exactly **11** satisfy \(j/i\le 5\). The same eleven exhaust \(j/i\le 47012560908/9401978009=5.0002840745848\ldots\). [OEIS A154587 source](https://github.com/oeis/oeisdata/blob/main/seq/A154/A154587.seq) · [Exact enumeration and endpoint certificate](certificate.json)

The last listed overlap is \(120197329614203475099994\), with ratio \(480546138652/94312420507\). The next possible overlap must exceed \(134404278972973663188258\). In particular, the full interval

\[
\left(\frac{480546138652}{94312420507},\ \frac{508175602622}{99625495641}\right]
\]

is free of overlaps and contains \(51/10\). The first endpoint is itself a ratio of an overlap. The further two-way enumeration goes beyond that term by 5,313,075,134 strictly later prime prefixes.

## Exact cutoffs

The existing Go programs exhaust all prime summand counts below \(i=76098848\), because they merge the two sequences through \(C_{327155751}=56647645005873632\), strictly between \(P_{76098847}\) and \(P_{76098848}\). The new computation starts at \(i=76098848\) and continues through \(i=99625495641\), with no missing ranks. The bridge includes both shared endpoint primes so that the independent runs agree there. The prefix counts below include their endpoints, and the combined count of 99,549,396,794 counts each of the two shared ranks once. [Initial exact merge and independent Go verifier](../encontros-3-para-1/README.md)

| Portion | First prime | Last prime | Prime prefixes |
|---|---:|---:|---:|
| Dense initial extension | 1,529,010,341 | 1,000,000,000,471 | 37,531,813,189 |
| Bridge | 1,000,000,000,471 | 2,597,969,646,739 | 56,704,508,472 |
| Tail | 2,597,969,646,739 | 2,749,999,999,991 | 5,313,075,135 |

These phases recover the remaining three published terms at the following exact ranks. The last row occurs both at the end of the bridge and at the beginning of the tail, and contributes once.

| Common value | \(p_i\) | \(b_j\) | \(i\) | \(j\) |
|---|---:|---:|---:|---:|
| 2,886,018,916,559,052,244,845 | 388,702,976,989 | 77,569,266,495 | 15,157,905,260 | 74,341,085,597 |
| 46,437,379,006,448,216,748,610 | 1,600,816,664,717 | 310,800,308,114 | 59,154,892,797 | 298,573,461,740 |
| 120,197,329,614,203,475,099,994 | 2,597,969,646,739 | 499,848,655,087 | 94,312,420,507 | 480,546,138,652 |

## Why the cutoffs give a result at every height

At an overlap, \(j/i=U_i/V_j\) for \(U_i=\sqrt{8P_i+1}/i\) and \(V_j=\sqrt{8C_j+1}/j\). The normalized upper sequence is strictly increasing from \(i=4\), and the normalized lower sequence is strictly decreasing from \(j=2\). At a verified upper endpoint \(I\), let \(J\) be the last lower rank with \(C_J<P_I\). Every later overlap has \(i>I\) and \(j>J\), hence

\[
\frac{j}{i}\ge \frac{U_I}{V_J}
=\frac{J}{I}\sqrt{\frac{8P_I+1}{8C_J+1}}>\frac{J}{I}.
\]

| \(I\) | \(J\) | \(P_I\) | \(C_J\) |
|---:|---:|---:|---:|
| 37,607,912,036 | 188,050,243,632 | 18,435,588,570,550,705,915,361 | 18,435,588,570,501,080,844,866 |
| 99,625,495,641 | 508,175,602,622 | 134,404,278,972,973,663,188,258 | 134,404,278,972,960,616,330,963 |

The strict inequality excludes every later rank ratio up to and including the displayed frontier. All earlier hits recorded in the respective scans satisfy the bound by exact integer multiplication. Strict monotonicity orders the ratios of earlier overlaps with \(i\ge4\), and the sole earlier overlap with \(i<4\) is 5, with ratio 1. This proves the half-open gap after the last listed overlap. The natural-number Lean proof uses the two squared normalized-mass comparisons and checks the literal endpoint inequalities. [Normalized-mass monotonicity](../ranks/RankMonotonicity.md) · [Lean frontier algebra](RatioFrontier.lean)

## Replay

One loop advances the lower summands one at a time until \(C_j\ge P_i\). The other visits prime gaps in the lower stream and inverts the exact increment \(mv+m(m+1)/2\) for \(m\) consecutive nonprimes after \(v\). Both compare every upper prefix in each chunk and agree on the number of hits, first hit, least difference and terminal point. They share libprimesieve 12.18. At both ends of each chunk, Deléglise–Rivat and Lagarias–Miller–Odlyzko independently check the prime sums, while Gourdon and Deléglise–Rivat independently check the prime counts. Adjacent chunks also agree on rank and prime-sum increments. The final triangular tests use the integer square root of \(8Y+1\) for each common value \(Y\). [Direct merge source](../intervalos-de-razao/paired_scan.c) · [Prime-gap inversion source](../intervalos-de-razao/gap_scan.c) · [Python driver](scan.py)

Use Python 3.10 or newer with primesieve 12.18, primecount 9.1 and primesum 1.8. To build on Linux, run this command from the same directory as this note.

```sh
cc -O3 -Wall -Wextra -shared -fPIC ../intervalos-de-razao/paired_scan.c ../intervalos-de-razao/gap_scan.c -lprimesieve -o paired.so
python3 -B scan.py 400 2200 control --workers 1 --verify-anchors --library ./paired.so
```

The control reports exactly 249 prime prefixes and two overlaps, 71208 and 74139. Windows defaults point to the workspace executables and the compiled library in `intervalos-de-razao`. Supply `--library`, `--dll-dir`, `--primesieve`, `--primecount` or `--primesum` to override the defaults. On Linux, keep `--library ./paired.so` when replaying the scans below.

```sh
python3 -B scan.py 1529010341 400000000000 core --workers 5 --step 25000000000 --verify-anchors
python3 -B scan.py 400000000001 1000000000500 to-five --workers 7 --step 30000000000 --verify-anchors
python3 -B scan.py 1000000000471 2597969646739 bridge --workers 10 --step 40000000000 --verify-anchors
python3 -B scan.py 2597969646739 2657969646738 after-catalog --workers 2 --step 15000000000 --verify-anchors --exact-lower-start 499848655087
python3 -B scan.py 2657969646739 2750000000000 to-51-over-10 --workers 3 --step 24000000000 --verify-anchors
python3 -B certificate.py --collect
```

Omit `--collect` to verify the bundled certificate using only Python's standard library. This validates the recorded joins, counts, exact ratios and square tests. Replay the native loops to reproduce the enumeration itself. [Certificate checker](certificate.py)

The Windows source replay used the workspace Clang and libprimesieve. From this directory, the same build and a distant control can be run in PowerShell.

```powershell
$researchWork = (Resolve-Path ../..).Path
$leanRoot = Join-Path $researchWork 'lean-4.33.1-windows'
$primeRoot = Join-Path $researchWork 'msys-crivo/ucrt64'
& "$leanRoot/bin/clang.exe" -O3 -march=native -Wall -Wextra -Werror -ffreestanding -shared -nostdlib '-Wl,--entry,scan_entry' -isystem "$leanRoot/include/clang" "-I$primeRoot/include" ../intervalos-de-razao/paired_scan.c ../intervalos-de-razao/gap_scan.c "$primeRoot/lib/libprimesieve.dll.a" -o rebuilt.dll
python -B scan.py 388700000000 388705000000 control-rebuilt-distant --workers 1 --verify-anchors --library ./rebuilt.dll
```

The source replay agrees on 187,499 prime prefixes and the single overlap \(2886018916559052244845\), the first of the three large terms in the table.

As a separate control, the interval from 1,600,816,600,000 to 1,600,816,700,000 contains 3,533 upper primes. Both rebuilt loops recover exactly one equality there, with common sum 46,437,379,006,448,216,748,610. For comparison with the published sequence, the collector uses the [fixed list of catalog values](a154587.txt). The collector requires all three portions, including the bridge.

The Lean kernel independently checks the triangularity of all thirteen literal values. For every member of the list, existence of an index giving the actual triangular sum is equivalent to the member being 28. This finite proof takes the list as input. Its exhaustiveness in the stated range comes from the two comparison algorithms and the monotonicity argument. Compile the file with Lean 4.33.1, Mathlib and the compiled original statement and shared definitions on the search path. [Formal catalog theorem](CatalogSquares.lean) · [Shared definitions](../../BaseDaProva.lean)
