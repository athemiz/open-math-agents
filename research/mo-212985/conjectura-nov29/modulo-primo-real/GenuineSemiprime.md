# Four triangular index classes for the actual lower prime sum

Let $P(b)$ be the sum of the primes at most a nonnegative integer $b$, $C(b)$ the sum of the remaining positive integers through $b$, and $T(t)=t(t+1)/2$. Suppose $Y=T(t)=C(b)$ and $U=P(b)$ is a product of two primes, initially allowing repeated factors. Lean proves the following for every cutoff $b$.

* A natural index $r$ satisfies $T(r)\equiv Y\pmod U$ if and only if it represents one of $t,b,-t-1,-b-1\pmod U$.
* Every $r<t$ fails this congruence. In particular the least nonnegative integer residue $Y\bmod U$ cannot be triangular, since $U<Y$.
* If $Y$ is also an upper prime sum, every strictly smaller triangular upper prime sum differs from $Y$ by a number indivisible by $U$.

The inputs are the filtered sums used in the statement. There is no minimum-size hypothesis, numerical search certificate or assumption about zeta zeros. The nontriangular residue condition is compatible with another triple. [Lean statement and proof of the four classes](GenuineFourClasses.lean) · [Least representative and canonical residue](CertifiedRemainders.lean) · [Original question](https://mathoverflow.net/questions/212985)

## How the actual sums give the gap bounds

Write $h=b-t$ and $J=b+t+1$. Partitioning the integers into primes and nonprimes gives $2U=hJ$. For cutoffs below 256 the Lean kernel checks that a semiprime sum and a triangular complementary sum never coincide, using the prime-factor count and the integer square root of the triangular discriminant.

For $b\ge256$, the existing upper bound $4U\le b^2$ combines with the new lower bound $4b<U$. The latter holds from $b=64$. Up to 4095, four literal evaluations and monotonicity cover the range. From 4096 onward, Chebyshev's lower bound in Mathlib gives $\pi(b)\ge4\sqrt b$, and counting distinct summands gives $\pi(b)^2\le 2U+\pi(b)$. These inequalities imply $h>4$, $J>3h$, and $U<Y$ at any meeting under consideration. [Lower bound for the sum of primes](MassAtEveryCut.lean) · [Weighted upper estimate](../../CotaPonderadaDosPrimos.lean)

The factors $h,J$ have opposite parity. Halving the even one gives a factorization of $U$ into integers $p,q$ with $2<p<q$, $p\mid h$ and $q\mid J$. Semiprimality makes both prime. Each divides exactly one of $h,J$, so neither divides $J-h=2t+1$. The two roots $t,-t-1$ are therefore distinct at each prime. The Chinese remainder theorem gives four distinct classes, represented by the two actual endpoints and their reflections. The least-index obstruction also uses $J>3h$. [Arithmetic of the gap](../resto-minimo/MinTriangular.lean) · [Chinese remainder argument](../resto-minimo/FourResidues.lean)

## Reproduction

Use Lean 4.33.1 with the repository's Mathlib and the compiled project modules on `LEAN_PATH`. Build the weighted upper bound and the two gap modules linked above, then compile `MassAtEveryCut.lean`, `CertifiedRemainders.lean`, and `GenuineFourClasses.lean` in order. The printed axiom reports list only `propext`, `Classical.choice`, and `Quot.sound`. [Shared formal definitions](../../BaseDaProva.lean)
