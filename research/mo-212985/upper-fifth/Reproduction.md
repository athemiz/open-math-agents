# Prime-prefix certificate for the fifth lower candidate

For \(n=1{,}865{,}955{,}979\) and \(r=1231\), the weighted Legendre sum \(S(n,r+1)\) contains the primes up to \(n\) and the products of two primes larger than \(r\). The inequality \(n<(r+1)^3\) excludes products of three such primes. The generated arithmetic checks establish

| Quantity | Value |
| --- | ---: |
| \(S(n,r+1)\) | 137673589067133674 |
| Semiprime correction | 54116685685761149 |
| \(P(n)\) | 83556903381372525 |
| \(P(n-1)\) | 83556901515416546 |
| Triangular candidate | 83556903098276790 |

The generator uses 198 weighted Legendre levels. It reuses the verified wheel and routes all terminal prefix queries through existing verified oracles. The largest terminal input is 38,957. There is one extra sieve band of 297,728 positions solely to answer semiprime quotients, extending the earlier certified table through 1,514,575. The proof checks the terminal prime via Lucas's test with witness 3 and factors \(2,3,389,266489\) of \(n-1\).

Build the fourth-endpoint prerequisites first. Then run the following from the research workspace with Lean 4.33.1 and the existing mathlib objects. The optional `--primesum` argument independently compares the numerical data with Deléglise–Rivat and Lagarias–Miller–Odlyzko. The Lean build is serial with one worker, and the two external algorithms serve only as audit controls.

```powershell
python work/upper-fifth/generate.py --bundle --primesum work/primesum-1.8/primesum.exe
$fiveModules = (Get-Content -Raw work/upper-fifth/manifest.json | ConvertFrom-Json).modules
& work/upper-fifth/build.ps1 -Modules $fiveModules
```

Add `work/upper-fifth` to `LEAN_PATH` along with the earlier module paths. `import FifthUpper` exposes `OMA.S_mo_212985.LowerFactors.Range.AfterFifth.fifth_prime_sum`, `fifth_bracket`, and `fifth_skipped`.

The 13 production modules compiled in 852.7 seconds total with one worker during the recorded run. All three final theorems depend on `propext`, `Classical.choice` and `Quot.sound`. [Per-module times, source hashes and axiom reports](build_record.json)
