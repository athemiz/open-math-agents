# The sixth lower cut

The certificate checks the single cutoff \(B=663\,430\,730\). It proves
that \(B\) is nonprime and that \(C(B)=T(646\,460\,121)\).

| Quantity | Value |
| --- | ---: |
| Weighted Legendre sum \(S(B,1104)\) | 17688752606989182 |
| Semiprime correction | 6573929866004748 |
| \(P(B)\) | 11114822740984434 |
| \(C(B)=T(646\,460\,121)\) | 208955344344897381 |

The cubic cutoff excludes products of three primes greater than 1103.
The proof uses the 181 existing verified levels in `FifthRoughCorrect`,
the semiprime identity in `FourthSemiprimeEval`, and a slice of the
already certified mask `FourthSmallBand001`. The largest prime-prefix
queries are 753,042 in the Legendre calculation and 600,933 in the
semiprime correction. Both fit the existing oracles. The generator emits
equations that the Lean kernel checks by reduction and builds no table
of prefix values through \(B\).

From the research workspace with the earlier Lean objects available, run

~~~powershell
python -B work/lower-sixth-endpoint/generate.py --primesum work/primesum-1.8/primesum.exe
& work/lower-sixth-endpoint/build.ps1
~~~

The `--primesum` check is optional. It separately runs Deléglise–Rivat
and Lagarias–Miller–Odlyzko with one thread each. The Lean proof uses
neither output. The build uses one Lean worker. The manifest records the
source hash, query limits and both independent audit results.

`import LowerSixthEndpoint` exposes the theorems `prime_sum`,
`not_prime`, `lower_value` and `lower_eq` in the namespace
`OMA.S_mo_212985.LowerSixthEndpoint`.

The recorded Lean build took 115.77 seconds with one worker. The
sum and equality theorems use `propext`, `Classical.choice` and
`Quot.sound`. The nonprimality theorem uses `propext` and `Quot.sound`.

After building `SixthUpper`, run

~~~powershell
& work/lower-sixth-endpoint/build.ps1 -Modules @('SixthEndpoint')
~~~

The linked theorem `LowerSixthEndpoint.sixth_endpoint` verifies
membership in the official triangular and nonprime-prefix sets and
excludes membership in the official prime-prefix set at the same
value. The recorded link took 40.55 seconds and used the three
usual Lean axioms.
