# The prime-prefix crossing at the sixth lower candidate

Let (P(x)) be the sum of the primes at most (x), and let (T(t)=t(t+1)/2). The sixth lower candidate has (t=646460121) and (Y=T(t)=208955344344897381). This certificate verifies the upper crossing.

| Quantity | Exact value |
| --- | ---: |
| (P(2983842708)) | 208955342350217937 |
| (Y) | 208955344344897381 |
| (P(2983842709)) | 208955345334060646 |
| (Y-P(2983842708)) | 1994679444 |
| (P(2983842709)-Y) | 989163265 |

The product bound (2983842709<1440^3) permits the weighted Meissel decomposition at sieve radius (1439). The checked rough mass is (345198871058718268), and the semiprime correction is (136243525724657622). Their difference is (P(2983842709)). The rough recursion reuses the first 198 checked Legendre levels from the fifth candidate and adds 26 levels. The old verified prime-prefix lookup is extended from (1514575) through (2072143) in three certified sieve bands. Lucas's test with witness (6) and the factorization (2983842708=2^2\cdot3\cdot7\cdot11\cdot3229267) proves that the terminal jump subtracts exactly (2983842709).

First build the [fifth-candidate prerequisites](../upper-fifth/Reproduction.md) in the research workspace. From its root, use Python 3.12 and Lean 4.33.1 with the existing mathlib objects.

```powershell
python -B work/upper-sixth/generate.py --primesum work/primesum-1.8/primesum.exe
& work/upper-sixth/build.ps1
python -B work/upper-sixth/audit.py
```

The optional `--primesum` argument checks both endpoints and the new oracle endpoint independently using Deléglise–Rivat and Lagarias–Miller–Odlyzko with one thread. The Lean arithmetic is independent of these programs. The build uses one worker and records source hashes, object hashes, module times and axiom reports in [build_record.json](build_record.json). The generated quantities and the ordered module list are in [manifest.json](manifest.json). The audit checks hashes, compiler diagnostics and the axiom reports, then separately checks primality by trial division and the arithmetic of the strict crossing. Its result is in [audit_record.json](audit_record.json).

Add `work/upper-sixth` and the prerequisite directories to `LEAN_PATH`. `import SixthUpper` exposes the endpoint equality `sixth_prime_sum`, the two endpoint equalities `sixth_bracket`, the strict inequalities `sixth_crossing`, the exact value `sixth_excess` and the exclusion `sixth_skipped` in the namespace `OMA.S_mo_212985.LowerFactors.Range.AfterSixth`.

The ten recorded modules took 794.5 seconds with one worker. All six reported theorems in `SixthUpper` depend only on `propext`, `Classical.choice` and `Quot.sound`. The intermediate `SixthRoughNumeric` log records redundant-tactic warnings, and `SixthUpper` compiled without warnings.
