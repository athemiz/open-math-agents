# Lower certificate through the predecessor of the fifth encounter

For genuine nonprime endpoints \(305{,}000{,}000\le B\le419{,}791{,}180\), the nonprime prefix \(C(B)\) is never triangular. The next endpoint satisfies \(C(419{,}791{,}181)=T(408{,}795{,}555)=83{,}556{,}903{,}098{,}276{,}790\).

| Anchor | Prime count | Prime prefix | Nonprime prefix |
| ---: | ---: | ---: | ---: |
| 305,000,000 | 16,508,424 | 2,445,116,662,950,713 | 44,067,383,489,549,287 |
| 419,791,180 | 22,334,096 | 4,555,414,934,306,181 | 83,556,902,678,485,609 |
| 419,791,181 | 22,334,096 | 4,555,414,934,306,181 | 83,556,903,098,276,790 |

The generator reuses the existing prime-gap and factor-band encodings. It emits 55 parts covering 5,825,672 prime increments and 2,797,252 possible factors. Every macro-mask has width 262,144. The last padded position is 419,819,072 and \(419{,}819{,}073<20{,}490^2\), so a prime table through 20,489 suffices. The kernel checks the identity of the table, the prime masks and all factor bands. In each gap the prime prefix is constant, and a triangular cut would give \(2P(B)=h(2B+1-h)\) for \(h=B-t\).

The independent Go checker uses the odd-only Eratosthenes sieve from 1 and an exact increasing triangular pointer. It verifies the 55 part boundaries and checks both 419,791,180 and its composite successor. [Manifest](manifest.json) · [Independent record](direct.json)

## Reproduction

From the project root, retain the library objects for the preceding lower certificate. The generator locates the shared source helpers in the project's outputs directory. Set the LOWER_FIFTH_STUDY environment variable to use another source location.

~~~powershell
python -B work/lower-fifth/generate.py
go run work/lower-fifth/check_direct.go -manifest work/lower-fifth/manifest.json
python -B work/lower-fifth/compile.py --workers 4 --resume
~~~

To reproduce the source hashes against a saved copy, pass that copy to the generator with --verify-manifest. The compiler hashes the individual sources and objects, records their timings and checks the axioms in a fresh import. It needs Lean 4.33.1, the corresponding Mathlib and the same compiled dependencies as the fourth certificate. The compiled objects from lower-fourth provide the starting prime sum and the exclusion at the inclusive left endpoint.

The module LimiteInferiorQuintoEncontro exports checked_before_fifth, clear_before_fifth and fifth_lower_eq in the namespace OMA.S_mo_212985.LowerFactors.Range.Fifth.

The recorded run compiled all 59 modules on their first attempts in 46 minutes 59.562 seconds. The main queue used four workers. A fifth worker precompiled parts 055 through 051 after an unrelated queue finished, and the main queue verified their hashes before reuse. A fresh import reported only `propext`, `Classical.choice` and `Quot.sound` for both final conclusions. [Build record](build_record.json) · [Axiom audit](AuditarLimiteInferiorQuinto.log)
