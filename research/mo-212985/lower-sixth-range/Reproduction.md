# Lower cutoffs between the fifth and sixth pairs

The range starts at the verified lower pair
\(C(419791181)=T(408795555)\). The checked state at this anchor leaves
its own triangular value outside the strict exclusion. The target
certificate excludes triangular nonprime prefixes at each genuine
nonprime cutoff \(419791181<B\le663430729\).

| Cutoff | Prime count | Prime sum | Nonprime sum |
| ---: | ---: | ---: | ---: |
| 419791181 | 22334096 | 4555414934306181 | 83556903098276790 |
| 663430729 | 34455225 | 11114822740984434 | 208955343681466651 |
| 663430730 | 34455225 | 11114822740984434 | 208955344344897381 |

The 117 generated Lean parts cover 12,121,129 prime increments and
5,824,208 candidate factors. The macro-masks have width 262,144, with
8,192-position slices. The final padded position is 663,585,101, and
the prime rows through 25,760 suffice for the padded masks. Between
successive primes, \(P(B)\) is constant. A triangular nonprime prefix
requires \(h(2B+1-h)=2P(B)\) with \(h=B-t\). The kernel independently
checks the complete candidate band and each proposed divisor, using
the same factor-gap encoding as the fifth certificate.

The independent Go checker uses an odd-only Eratosthenes sieve from 1
and an exact increasing triangular index. It checked every part
boundary against the manifest and directly examined every nonprime
prefix in the required interval. Including the starting cutoff and
the next cutoff, it found just the two pairs listed in the table.
Primesum's Deléglise–Rivat and Lagarias–Miller–Odlyzko algorithms
independently reproduced both prime-sum anchors. The kernel proof
uses the earlier lower certificate for the starting value.

## Reproduction

Run from the project root with the earlier Lean objects available.
The generator locates the shared source helpers in `outputs` by
default. Set `LOWER_SIXTH_STUDY` to point to those helpers elsewhere.

~~~powershell
python -B work/lower-sixth-range/generate.py
go run work/lower-sixth-range/check_direct.go -manifest work/lower-sixth-range/manifest.json
python -B work/lower-sixth-range/compile.py --workers 3 --resume
~~~

The manifest records the source hashes. Pass a saved manifest
as `--verify-manifest` to check deterministic regeneration.
Each Lean subprocess uses one worker. The driver records source
and object hashes with the Lean version so subsequent commands
can reuse completed modules. The final step is a fresh import
and axiom audit.

`import SixthLowerRangeCertificate` exposes `fifth_lower_at_start`,
`checked_before_sixth` and `clear_before_sixth` in the namespace
`OMA.S_mo_212985.LowerFactors.Range.BeforeSixth` after the build.
The separately compiled following pair is in `LowerSixthEndpoint`.
