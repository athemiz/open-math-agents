# The nonprime-prefix jump at 600,605,016,143,706,003

The triangular number $T(1095997277)=600605016143706003$ lies strictly between the sums of the nonprimes through 1,123,993,715 and 1,123,993,716. The Lean theorem excludes every integer in the open interval from 600,605,015,220,755,339 to 600,605,016,344,749,055. The triangular number is 922,950,664 above the lower endpoint and 201,043,052 below the higher endpoint. [Interval theorem](UpperTriangleLowerCut.lean) · [Kernel audit](UpperTriangleLowerCut.log)

| Quantity | Exact value |
| --- | ---: |
| Weighted Legendre sum $S(1123993716,1104)$ | 50,716,071,600,434,999 |
| Semiprime correction | 19,640,150,579,442,868 |
| Prime sum at both cutoffs | 31,075,921,020,992,131 |
| $C(1123993715)$ | 600,605,015,220,755,339 |
| $T(1095997277)$ | 600,605,016,143,706,003 |
| $C(1123993716)$ | 600,605,016,344,749,055 |

The generator specializes both numerical proof routines from [the sixth lower-cut certificate](../lower-sixth-endpoint/generate.py). The radius (1103) makes the three-factor term vanish. Every terminal prefix in the rough recursion is at most (1071490), and every quotient in the semiprime correction is at most (1018110). Both bounds are inside the existing certified oracle through (1216847). The kernel also checks (1123993716=2\cdot561996858), so the prime prefix sum is the same at the preceding cutoff.

With the earlier Lean objects available, run the following from the research workspace.

```powershell
python -B work/upper-triangle-lower-cut/generate.py --primesum work/primesum-1.8/primesum.exe
& work/upper-triangle-lower-cut/build.ps1
```

The optional `--primesum` argument compares the prime sums at both endpoints with Deléglise–Rivat and Lagarias–Miller–Odlyzko, using one thread for each run. The Lean proof uses the generated equations and checks their arithmetic independently of these two programs. The [manifest](manifest.json) records all four controls and the hash of the shared generator. The one-worker build records its timing, source and object hashes, dependency hashes, and the kernel's reported axioms in [build_record.json](build_record.json).

With `work/upper-triangle-lower-cut` on `LEAN_PATH`, `import UpperTriangleLowerCut` exposes `lower_bracket`, `strict_bracket`, `triangular_value_skipped`, and `interval_disjoint` in `OMA.S_mo_212985.UpperTriangleLowerCut`. The interval theorem excludes every integer strictly between the two lower sums from the official `nonprimeSums` set.

The recorded Lean 4.33.1 build took 203.18 seconds. All eight axiom reports use only members of the set containing `propext`, `Classical.choice` and `Quot.sound`. Regeneration reproduced the source and manifest byte for byte. Both independent prime-sum algorithms gave $P(5122568573)=600605016143706003$, and trial division verified that 5,122,568,573 is prime. The kernel certifies the exclusion from the nonprime sums. [Ten known triangular prime-prefix sums](https://oeis.org/A066527/b066527.txt)
