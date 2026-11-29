# A prime-prefix jump and a longer interval of uniqueness

Lean proves that **28 is the only common value through 83,568,312,562,891,379**, inclusive. It also excludes every triangular prime-prefix sum in the separate closed interval **[208,937,170,806,672,037, 208,973,311,797,279,654]**. The interval between those two results still relies on the existing computational search. [Final Lean theorems](local-prime-masses/SingletonAtPrimeWindows.lean) · [Fresh import and axiom report](local-prime-masses/AuditSingletonAtPrimeWindows.log) · [Computational coverage](ContinuousCoverage36200.md)

## The jump at 2,983,842,709

Let `T(t)` be the sum of the integers from 1 to `t`, `P(n)` the sum of the primes up to `n`, and `C(n) = T(n) − P(n)`. The cutoff 663,430,730 is even. Its prime sum is 11,114,822,740,984,434, giving the exact overlap

```text
C(663430730) = T(646460121) = 208955344344897381.
```

The last prime sum below this target is **208,955,342,350,217,937**. Adding the prime 2,983,842,709 gives **208,955,345,334,060,646**. The target is 1,994,679,444 above the first value and 989,163,265 below the second. Monotonicity rules out any prime prefix at the target. Lean checks both sums, terminal primality, the lower overlap and the exclusion for the original integer sets. Independent runs of Deléglise–Rivat and Lagarias–Miller–Odlyzko returned the same endpoint sums. [Lower certificate](lower-sixth-endpoint/Reproduction.md) · [Upper certificate](upper-sixth/Reproduction.md) · [Combined theorem](lower-sixth-endpoint/SixthEndpoint.lean)

## Extending the covered values

Around each of the terminal primes 1,865,955,979 and 2,983,842,709, sieve masks identify the prime jumps in 131,072 positions on each side. The kernel checks the starting value and each of the 24,329 increments across these four windows. A triangular value would make eight times the running sum plus one an odd square. No running sum passes that test. [Mask and prefix checks](local-prime-masses/Reproduction.md)

The checked intervals can be extended to just before and just after their neighboring triangular values. At the upper end of the first window, the next triangular number is `T(408823464) = 83568312562891380`. The window overlaps the earlier continuous proof, so its predecessor is the new inclusive bound. The second window lies strictly beyond that bound. Its neighboring triangular values are `T(646432008) = 208937170806672036` and `T(646487914) = 208973311797279655`. [Window extension lemma](PadTriangularWindows.lean) · [Earlier continuous theorem](SingletonThroughFifth.md)

There is also a shorter certificate for narrower windows using only local sum bounds. For two nonprime cutoffs above 3, at least every second position is nonprime. This bounds the sum of the offsets of any fixed number of new nonprimes. At the prime end, the change in the sum of a given number of primes lies between that number times the two endpoint cutoffs. Applying both necessary conditions to each nearby triangular index excludes all common values strictly between 83,555,373,392,309,391 and 83,559,181,740,237,885 at the first anchor, and between 208,952,943,398,903,028 and 208,957,896,577,250,415 at the second. These proofs use the mass bounds for the four windows without inspecting the individual jumps for triangularity. [Nonprime offset bounds](NonprimeWindowBounds.lean) · [Joint test](joint-rank-window/JointRankWindowCore.lean) · [First application](joint-rank-window/JointRankWindowAtFifth.lean) · [Second application](joint-rank-window/JointRankWindowAtSixth.lean)

## Reproduction

Build the earlier continuous theorem and the two endpoint certificates using the linked instructions. Build the modules in the following order in the same research workspace with Lean 4.33.1.

```powershell
foreach ($module in 'NonprimeWindowBounds','NonprimeWindowTest','WindowTransferCore','PrimeWindowTest','PadTriangularWindows') {
    & work/rodar_lean_pesquisa.ps1 -Source "work/$module.lean" -Jobs 1 -Object
    if ($LASTEXITCODE) { exit $LASTEXITCODE }
}
& work/lower-sixth-endpoint/build.ps1 -Modules @('SixthEndpoint','RankWindowAtSixth')
& work/fifth-boundary/build.ps1 -Modules RankWindowAtFifth
& work/local-prime-masses/build.ps1 -Modules @('LocalPrimeMassRows','LocalPrimeMasses','LocalPrimeScanCore','LocalPrimeScans','LocalPrimeWindows')
& work/local-prime-masses/build.ps1 -Modules @('SingletonAtPrimeWindows','AuditSingletonAtPrimeWindows')
& work/joint-rank-window/build.ps1
```

The fresh import reports only `propext`, `Classical.choice` and `Quot.sound` for the continuous singleton and the separate exclusion interval. The unrestricted conjecture remains open.
