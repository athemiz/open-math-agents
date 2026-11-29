# The semiprime correction at the fourth candidate

The triangular number $T(296651209)=44000970048906445$ also occurs among the nonprime prefixes. It is their fourth coincidence above $10^{14}$. Exact prime-summation programs place it between the prime sums at the integer cutoffs 1343338848 and 1343338849. This package certifies one of the two integer calculations needed to establish that bracket in Lean.

At $n=1343338849$, sieve by every prime through $r=1103$, retaining the primes themselves. Since $n<(r+1)^3$, each composite that survives is a product of exactly two primes. Writing the smaller factor first counts a square once and counts each product of unequal primes once. The total weight of these composites is

\[
\sum_{r<p\le\sqrt n}p\big(P(\lfloor n/p\rfloor)-P(p-1)\big)
=28397779524081127.
\]

Here $P(x)$ denotes the sum of the primes at most $x$. Lean certifies the displayed equality in `FourthMeissel.semiprimes_target`. It also certifies that 1343338849 is prime. Subtracting the computed correction from the full weight of the sifted terms gives $P(n)$. The exact full sifted weight is the remaining input to the conditional theorem `prime_value_of_meissel`. [Semiprime decomposition](lean-after-fourth/FourthMeissel.lean) · [Exact correction](lean-after-fourth/FourthSemiprimeNumerics.lean) · [Conditional endpoint theorem](fourth-boundary/SaltoDoQuartoPorMeissel.lean)

The larger prime-prefix lookup is certified for every argument from 0 through 1216847. A second, dense lookup covers all 36864 arguments from 0 through 36863. The latter is intended for the descending Legendre recurrence. Lean verifies the 128 increments in each of 288 pages against bits of the first certified sieve. It verifies the transition across page boundaries as well. Both lookup theorems use only the usual Lean axioms. [Larger lookup](lean-after-fourth/FourthPrimeOracle.lean) · [Dense lookup](fourth-fast-oracle/FastFourthRead.lean) · [Legendre recurrence](fourth-boundary/DescidaLegendrePorPrimos.lean)

The reproduction notes give the Lean and Mathlib revisions, the order of imports, the generating programs and the independent numerical checks. Paths starting with `work/` in those notes refer to the workspace containing this research directory and the earlier compiled modules. The generated Lean input is included so the kernel checks can also be run directly after the prerequisite modules are built. [Semiprime reproduction](fourth_upper_reproduction.md) · [Recorded build and hashes](fourth_upper_manifest.json) · [Dense-table reproduction](fourth-fast-oracle/Reproduction.md)
