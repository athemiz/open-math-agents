# Uniqueness through 44,067,383,554,687,502

Let $T(t)=t(t+1)/2$, $P(x)$ be the sum of the primes up to $x$, and $C(x)=T(x)-P(x)$. The number 1 is included in $C$. On the original integer sets of MathOverflow 212985, the intersection of the three prefix-sum sets with the closed half-line ending at **44,067,383,554,687,502** is exactly $\{28\}$. The witnesses for 28 are the triangular index 7, nonprime cutoff 9 and prime cutoff 11. [Official statement](https://github.com/lefttosolve2/open-math-agents/pull/12158) · [Bounded theorem](fourth-boundary/Certificado305Milhoes.lean) · [Independent import in the official namespace](fourth-boundary/AuditarCertificado305Milhoes.lean)

The preceding theorem covered every value through 4,720,790,338,332,705. The new lower certificate checks every integer cutoff from 100,000,000 through 305,000,000. In that closed range exactly one nonprime prefix is triangular,

$$
 C(304770375)=T(296651209)=44000970048906445.
$$

The result also handles prime cutoffs, at which the nonprime sum repeats its preceding value. The prime-prefix proof places the displayed value strictly between $P(1343338848)$ and $P(1343338849)$. [Previous formal bound](HundredMillionLowerCutoff.md) · [Lower classification](lower-fourth/LimiteInferiorQuartoEncontro.lean) · [Prime-prefix exclusion](CubeRootSieveAtTheFourthEndpoint.md)

At the final lower cutoff, the values are

$$
 T(296875001)=44067383257812501
 < C(305000000)=44067383489549287
 < T(296875002)=44067383554687503.
$$

Consecutive triangular numbers leave no triangular candidate between the final nonprime sum and $T(296875002)$. Thus the inclusive bound extends to $T(296875002)-1$. [Boundary calculation and transfer](fourth-boundary/Fronteira305Milhoes.lean)

## Reproduction

The lower generator produces 98 parts before the candidate and one after it. The manifest gives the source hash and endpoints for each part; the build record gives its kernel outcome. A separate Go implementation starts its sieve at 1 and compares each actual nonprime sum with the adjoining triangular values through the whole interval. [Generator and instructions](lower-fourth/README.md) · [Manifest](lower-fourth/manifest.json) · [Build record](lower-fourth/build_record.json) · [Independent scan](lower-fourth/direct.json)

After rebuilding the earlier theorem and the prime-prefix exclusion, generate and compile the lower interval following its instructions. From the workspace root, compile the two final modules and check that their axiom reports contain only the standard Lean axioms. The independent full-range computational search continues beyond this kernel-certified bound. [Computational coverage](ContinuousCoverage36200.md)

~~~powershell
& work/fourth-boundary/build_named_pieces.ps1 -Modules Certificado305Milhoes,AuditarCertificado305Milhoes
~~~

