# Recognizing a target from two earlier prime sums

Let $P(n)$ denote the sum of the primes through $n$. Let $r<p$ be consecutive primes with $p\ge400{,}000{,}000$, and take any integer $Y$ in the jump $P(r)<Y\le P(p)$. To decide whether $Y$ is a prime-prefix sum, form the following **two products using earlier prime sums**.

| Predicted from the target | Computed from the primes |
| --- | --- |
| $8(Y-p-r)+1$ | $8P(r-1)+1$ |
| $8(Y-p)+1$ | $8P(r)+1$ |

Multiply the two entries in each row. **Both products are squares if and only if $Y=P(p)$.** This test applies to every integer in every prime jump above the stated threshold. For the conjecture one takes $Y=T(t)=C(B)$, where $T(t)=t(t+1)/2$ and $C(B)=T(B)-P(B)$ at a nonprime cutoff. The outstanding question is whether one row must fail for every such target beyond the verified range. [Criterion in Lean](history-crossing/PrimeHistoryAllLarge.lean) · [Reduction on the original integer sets](history-crossing/PrimeHistoryReduction.lean)

## Why two positions suffice

For positive integers, a product is a square precisely when its factors have the same squarefree part. Fix an odd positive $A$, a positive displacement $E$, and $C=A+8r$ with $r>0$. Suppose both $A(A+8E)$ and $C(C+8E)$ are squares. Write $z^2=A(A+8E)$. Then $A<z<A+4E$, and $z$ is odd. Set $m=(A+4E-z)/2$, and define $n$ in the same way at $C$. These are integers strictly between 0 and $2E$. The two square identities give

$$
 m(A+4E-m)=n(C+4E-n)=4E^2.
$$

Subtracting the resulting expressions for $A$ and $C$ gives

$$
 C-A=(m-n)\left(\frac{4E^2}{mn}-1\right).
$$

The factor in parentheses is positive and exceeds $A^2/(4E^2)$. To see the latter inequality, multiply $A+4E-m$ and $C+4E-n$. Their product exceeds $(A+2E)^2>A^2+4E^2$. Thus $m-n\ge1$ and **$A^2<32rE^2$**. This gives an integer obstruction with no prime assumptions. [Kernel proof](history-class/HistoryClass.lean)

Take any two targets $x<y$ in the jump, set $E=y-x<p$ and $A=8(x-p-r)+1$. Then $A\ge8(P(p)-3p)+1$. A bound proved in Lean from Mathlib's Chebyshev estimate gives

$$
 (8(P(p)-3p)+1)^2\ge32p^3\qquad(p\ge400{,}000{,}000).
$$

Consequently $A^2\ge32rE^2$. Two different targets in the jump can never share both of their predicted squarefree parts. At $y=P(p)$ the predicted entries are exactly those of the genuine preceding prefixes. This proves the test. The growth bound uses the explicit lower bound for the number of primes through $p$, followed by a lower bound for the sum of that many distinct positive integers. [Prime-mass bound](history-growth/HistoryPrimeGrowth.lean) · [Injectivity proof](history-crossing/PrimeHistoryCriterion.lean)

## How often a single row is ambiguous

Within one jump, either predicted row consists of $p$ values, each eight greater than the preceding one. Write $A_0$ for its least value. If two of them are $d u^2$ and $d v^2$ with $d$ squarefree and $u<v$ odd, their difference is $8E$ for some $0<E<p$. Since $v-u\ge2$, this gives $4E^2>d A_0$. Thus all repeated classes have $d<4p^2/A_0$. For each such $d$, the interval contains at most $1+2p/\sqrt{d A_0}$ possible odd roots. Summing this bound shows that at most $O(p^2/A_0)=O(\log p)$ of the $p$ targets belong to a repeated class in that row. Here $A_0\sim4p^2/\log p$ follows from the prime number theorem by partial summation. [Prime-sum estimates](QuarticCurvesAtLowerPrefixes.md)

At all 19 tested endpoints where the lower target was skipped, either row on its own identifies the actual upper endpoint uniquely within the entire jump. At the known solution $p=11$, the older row gives the same class for 24 and 28; the newer row distinguishes them. The program checks this without factoring large discriminants. For an actual entry $d u^2$, the nearest earlier entry of the same class has root $u-2$, and the two targets differ by $d(u-1)/2$. Only the small squarefree parts allowed by the preceding bound have to be tested.

## Small-prime certificates of a mismatch

For any nonsquare row product $D$, its two row entries are both $1\bmod 8$, so $D\equiv1\pmod8$. The Jacobi character $n\mapsto(n/D)$ modulo the whole integer $D$ is nonprincipal. This follows by factoring $D$ and choosing, by the Chinese remainder theorem, a unit with Legendre symbol $-1$ at just one factor of odd multiplicity. By reciprocity, at odd primes the character is $(D/\ell)$, including zero at prime divisors of $D$.

Pollack's Theorem 1.1 supplies more than $D^\kappa$ primes $\ell\le D^{1/(4\sqrt e)+\eta}$ on which this character is $-1$, for every fixed $\eta>0$ and sufficiently large $D$. Because $p^3\ll D\ll p^4$, for every fixed $\epsilon>0$ and all sufficiently large $p$ every false target in the jump has a row whose two entries have **opposite nonzero Legendre symbols** at more than $p^\delta$ distinct primes $\ell\le p^{1/\sqrt e+\epsilon}$ for some $\delta=\delta(\epsilon)>0$. This exponent is approximately 0.607. Choosing $\epsilon$ small puts the witnesses below the triangular index at any large triangular target, since the growth bound gives $Y\gg p^{3/2}$. Both historical prime sums then include the detecting prime as a summand. The character bound is a consequence of the cited paper; the Lean results above use only the integer products. [Pollack, *Bounds for the first several prime character nonresidues*, Theorem 1.1](https://arxiv.org/abs/1508.05035)

## Controls on genuine prime sums

At $Y=208955344344897381$, the last two primes are $r=2983842671$ and $p=2983842709$, with $P(r-1)=208955339366375266$. The entries in the first row reduce to 3 and 8 modulo 11. The entries in the second reduce to 2 and 1 modulo 3. Each product is 2 modulo its respective prime, a quadratic nonresidue. Lean certifies the preceding prime, the earlier mass and both obstructions. [Sixth crossing in Lean](history-crossing/SixthHistoryWitnesses.lean) · [Axiom audit](history-crossing/SixthHistoryWitnesses.log)

For all 20 positive triangular/nonprime coincidences from the archived lower search starting at 28, the test retained 28 alone. The verifier recomputed the prime sum through $r-1$ by Deléglise–Rivat and checked which of the small primes through 257 detect a mismatch. The smallest lower overlap, 1, is below the range where two preceding primes exist. [Computed controls](history-crossing/controls.json) · [Published lower-pair inventory](cobertura_36t.json)

Two smaller complete prime jumps illustrate why the proof uses both rows. In the 1,009 integer targets of the jump ending at 1,009, one first-row squarefree part occurs three times and one second-row part occurs twice. All 1,009 ordered pairs are distinct. In the jump ending at 7,919 the corresponding maximum multiplicities are three and three, and all 7,919 ordered pairs are distinct. These two finite examples are below the uniform theorem's threshold.

With the preceding research objects and Mathlib for Lean 4.33.1 available, run the commands below from the workspace root. The last command is an independent numerical check.

```powershell
& work/history-crossing/build.ps1
python -B work/history-crossing/check_history.py work/cobertura_36t.json --primesum work/primesum-1.8/primesum.exe
```
