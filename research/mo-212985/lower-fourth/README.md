# Lower endpoints through 305 million

In the closed interval of nonprime cutoffs $100{,}000{,}000\le b\le305{,}000{,}000$, the only triangular nonprime-prefix sum is

\[
C(304770375)=T(296651209)=44000970048906445 .
\]

The generated Lean modules use `LowerFactors.State` from `CrivoDosFatoresInferiores.lean`. The pre-hit state starts from the verified prime sum at 99,999,999, transported to its composite successor. Its coverage ends at 304,770,374. The post-hit state starts at the composite cutoff 304,770,375 and ends at 304,999,999. The boundary module verifies directly that 305,000,000 is composite and its prefix sum lies strictly between $T(296875001)$ and $T(296875002)$. The lower endpoint 100,000,000 is also handled by its exact nontriangular value.

The same pair is unique when prime cutoffs are allowed. At any prime cutoff in the interval the nonprime sum equals its value at the preceding even composite. That preceding cutoff would have to equal 304,770,375, whose successor is composite.

| Range of new cutoffs | Primes | Factor candidates |
| --- | ---: | ---: |
| 100,000,001–304,770,374 | 10,735,175 | 5,145,915 |
| 304,770,376–304,999,999 | 11,794 | 5,579 |

The proof generator reuses the prime-gap encoding and the factor-band rule of `generate_lower_factor_certificate.py`. Each macro-mask covers 262,144 positions. The last padded positions in the first and second ranges are 304,996,608 and 305,032,519. Both are below $17466^2=305061156$. The kernel checks the exact table of primes through 17,465 and checks the macro-masks against that table. Within each gap the prime-prefix sum is constant. A potential triangular lower prefix would give $2P(b)=h(2b+1-h)$, with $h=b-t$. The kernel verifies that the short bands retain all possible $h$ and that each retained factor fails the divisibility, parity or index condition.

`direct.json` records the independent whole-range computation. `check_direct.go` applies an odd-only Eratosthenes sieve from 1 and compares the current nonprime sum at every cutoff to an exact triangular pointer. The verifier also checks each of the 99 generated parts for its starting and final prime sums and number of added primes. This computation provides a separate check of the enumeration before the kernel validates its certificate.

## Reproduction

Run from the project root, with the Lean 4.33.1 objects used for the preceding 100 million certificate retained under `work`. The Python generator locates the established source modules in `outputs`. Use the `LOWER_FOURTH_STUDY` environment variable for a different source location.

~~~powershell
python -B work/lower-fourth/generate.py
go run work/lower-fourth/check_direct.go -manifest work/lower-fourth/manifest.json
& work/lower-fourth/compile.ps1 -Workers 6 -Resume
python -B work/lower-fourth/audit_build.py --require-complete --output work/lower-fourth/build_record.json
~~~

`LimiteInferiorQuartoEncontro.lean` assembles the generated modules. Its public theorems are in `OMA.S_mo_212985.LowerFactors.Range.Fourth`. `AuditarLimiteInferiorQuarto.lean` checks their import and reports the axioms of the full classification.
