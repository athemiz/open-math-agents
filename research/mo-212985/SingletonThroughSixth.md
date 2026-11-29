# Joining the verified intervals at the sixth lower coincidence

Lean proves that the intersection of the three original sets through **208,981,195,057,696,006**, inclusive, is exactly $\{28\}$. A separate exhaustive computation reaches 633,885,438,327,708,999,026,813,890. The final kernel audit reports only `propext`, `Classical.choice` and `Quot.sound`. [Final audit](sixth-boundary/AuditAfterSixthBlock.log) · [Sixth-window audit](sixth-boundary/AuditContinuousSixth.log) · [Larger computational range](ContinuousCoverage36200.md)

The sixth interval uses the original integer sets from MathOverflow 212985. The three sums giving 28 stop at 7 for all positive integers, 9 for the nonprimes, and 11 for the primes. The preceding continuous proof reached 83,568,312,562,891,379. A second proof excluded triangular prime sums in a separate interval around the sixth lower coincidence. [Official statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-212985.lean) · [Earlier windows](SixthCrossingAndWindows.md)

Let $T(t)=t(t+1)/2$, let $P(B)$ sum the primes through $B$, and let $C(B)=T(B)-P(B)$. The lower certificate covers every nonprime cutoff $419791181<B\le663430729$. No $C(B)$ in this range is triangular. The start is a lower coincidence. The next lower coincidence is at the even cutoff 663,430,730, where $C(B)=T(646460121)=208955344344897381$. That value lies between the consecutive prime-prefix sums 208,955,342,350,217,937 and 208,955,345,334,060,646. [Range certificate](lower-sixth-range/SixthLowerRangeCertificate.lean) · [Following endpoint](lower-sixth-endpoint/SixthEndpoint.lean)

To cover the intervening cutoffs, the 117 parts certify 12,121,129 prime increments. Between increments, a lower coincidence requires an integer $h=B-t$ satisfying $h(2B+1-h)=2P(B)$. The kernel checks the factor candidates in those intervals. An independent odd-only sieve from 1 also checks every nonprime cutoff and every part boundary. [Certificate generation and reproduction](lower-sixth-range/Reproduction.md) · [Independent check](lower-sixth-range/direct.json)

Monotonicity transfers the exclusion on lower cutoffs to a statement on the values of the three original sums. It reaches the integer immediately before the sixth lower coincidence, 208,955,344,344,897,380. The independently certified window around that coincidence begins at 208,937,170,806,672,037 and ends at 208,973,311,797,279,654. The overlap makes the final value interval continuous. [Transfer proof](sixth-boundary/ExtendAcrossSixth.lean) · [Combined theorem](sixth-boundary/ContinuousSixth.lean) · [Fresh import](sixth-boundary/AuditContinuousSixth.lean)

## Extension beyond the upper window

Two independent Lean calculations exclude a triangular nonprime sum at each genuine nonprime cutoff from 663,438,923 through 663,471,690. One uses sums over 64 blocks of 512 positions. The other checks the factors of the intervening prime sums. At the start, the nonprime sum is 208,960,522,453,714,884, inside the sixth prime window. At the end it reaches 208,981,195,057,696,007. Monotonicity transfers the cutoff certificate to every value through **208,981,195,057,696,006**. [Block calculations](lower-block-kernel/Reproduction.md) · [Transfer](sixth-boundary/AfterSixthBlock.lean) · [Combined theorem](sixth-boundary/AuditAfterSixthBlock.lean)

## Reproduction

Build the preceding windows, the lower certificate and the block calculations using the linked instructions. With those Lean objects in place and Lean 4.33.1, run the following command from the research workspace root. [Earlier build](SixthCrossingAndWindows.md) · [Lower build](lower-sixth-range/Reproduction.md) · [Block build](lower-block-kernel/Reproduction.md)

~~~powershell
& ./work/sixth-boundary/build.ps1
~~~
