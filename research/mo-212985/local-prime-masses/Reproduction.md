# Prime sums in four local windows

For each terminal prime \(p\), the two windows are \((p-131072,p]\)
and \((p,p+131072]\). The certified sum of the primes in each window is
computed from its composite mask using the verified SWAR aggregation
in `SomaDaMascaraPrima`. The masks use certified sieve rows through
54,625. No prime prefix is evaluated at an endpoint.

| Terminal prime | Side | Prime sum in window |
| ---: | --- | ---: |
| 1865955979 | left | 11387529835131 |
| 1865955979 | right | 11408855477370 |
| 2983842709 | left | 18174185727399 |
| 2983842709 | right | 17966114403015 |

Each sum exceeds 5,000 times the largest integer in its window. The
independent prime-count checks, by Deléglise–Rivat and Gourdon, gave
6,103, 6,114, 6,091 and 6,021, in the table's order.

Reproduce from the research workspace with the earlier Lean objects.

~~~powershell
python -B work/local-prime-masses/generate.py
& work/local-prime-masses/build.ps1
~~~

The build uses one worker. `import LocalPrimeMasses` exposes the four
exact increments and the inequalities `fifth_mass_bounds` and
`sixth_mass_bounds` under `OMA.S_mo_212985.LocalPrimeMasses`.

## Exact triangularity checks

The second generator packs the prime gaps of the same masks into
8,192-position slices. The kernel checks the decoded positions and
each running prime sum, with a modular prefilter followed by the exact
integer square test. The initial value is checked as well. This gives
the following closed value intervals containing no triangular prime
prefix.

| Anchor | First value | Last value |
| --- | ---: | ---: |
| Fifth | 83545515851537394 | 83568312236849895 |
| Sixth | 208937171148333247 | 208973311448463661 |

~~~powershell
python -B work/local-prime-masses/generate_scans.py
& work/local-prime-masses/build.ps1 -Modules @('LocalPrimeScanCore','LocalPrimeScans')
# After FifthUpper and SixthUpper have been built
& work/local-prime-masses/build.ps1 -Modules @('LocalPrimeWindows')
~~~

`LocalPrimeScans` takes the left endpoint sum as its hypothesis.
`LocalPrimeWindows` obtains it from the certified prime prefix at the
terminal prime and the exact left increment, leaving no extra
hypothesis in its two set equalities.

The logged one-worker times were 175.30 seconds for the sieve rows,
64.32 seconds for the exact masses and inequalities, 38.74 seconds
for the link to the official sets, 52.52 seconds for the packed-gap
scan and 41.30 seconds for the anchor substitutions. All of the final
theorems use `propext`, `Classical.choice` and `Quot.sound`.
