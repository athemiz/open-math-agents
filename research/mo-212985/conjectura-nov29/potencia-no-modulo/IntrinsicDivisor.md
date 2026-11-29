# A square-divisor test for the two actual prefix sums

For any positive nonprime cutoff $b$, write $U=P(b)$ for the sum of primes through $b$ and $Y=T(b)-U$ for the sum of nonprimes through $b$, including 1. Define

$$D=\gcd\bigl(U,(2b+1)^2\bigr).$$

**If $D$ is not a square, this cutoff cannot give a triple.** If $Y=T(t)$, then

$$D=\gcd(2b+1,2t+1)^2=\gcd(b-t,b+t+1)^2.$$

Indeed $(2b+1)^2=8U+(8Y+1)$, and $8Y+1$ is odd. Therefore $D=\gcd(U,8Y+1)=\gcd((2b+1)^2,8Y+1)$. If $Y$ is triangular, both arguments in the last gcd are squares. For the second expression put $h=b-t$ and $J=b+t+1$. The two centered indices are $J+h$ and $J-h$. Their gcd is odd and dividing their sum and difference shows it divides both $h$ and $J$. The reverse divisibility is immediate. This argument includes the case $U=0$.

The Lean theorem **genuine_intrinsic_gcd** proves both identities for all nonnegative cutoffs using the single hypothesis that the actual nonprime sum equals the actual triangular sum. [Formal gcd identities](IntrinsicGCD.lean)

The test detects two of the thirteen positive equalities between the prime and nonprime sums from the rank search. For the common sum 11,101,148,723,618 it gives $D=5$, and $8Y+1$ leaves remainder 20 modulo 25. For 120,197,329,614,203,475,099,994 it gives $D=3$, and $8Y+1$ leaves remainder 3 modulo 9. Each residue is divisible by the prime exactly once, which rules out a square. The thirteen cases alone give no lower bound on the proportion of all future equalities detected by the test. [Two-way search](../intersecoes-distantes/README.md)

## An exact test at the upper prime

Let $p$ be the first prime for which $P(p)\ge Y$, with $P(p-1)<Y$. Whenever $D>p$,

$$P(p)=Y\quad\Longleftrightarrow\quad D\mid 8P(p)+1.$$

In that case $D$ never divides $8P(p-1)+1$. More generally, any positive odd divisor $M$ of $8Y+1$ with $M>p$ gives these conclusions. The difference between $8P(p)+1$ and $8Y+1$ is $8(P(p)-Y)$. Since $M$ is coprime to 8, divisibility forces the overshoot to be a multiple of $M$, and the overshoot lies in $[0,p)$. The deficit at the preceding sum lies in $(0,p]$. The Lean proof works directly with the actual filtered prime sum and its bound on a single increment. This extends the same upper test beyond the case where $U$ is a prime power. [Formal proof](PrimeCrossing.lean) · [Prime-power classes and choice of a larger modulus](RaizesNaPotencia.md)

## Exact checks

Among the 921,502 positive nonprime cutoffs through one million, the square test rules out 131,987. Five give $D>p$, including $b=178$, where $Y=12{,}844$, $D=441$, and $p=383$. The upper sum differs from $Y$ in each of these five cases. Among the 21 recorded triangular lower cutoffs, the only positive lower prime sums with $D>1$ occur at $b=30{,}808$ and $41{,}653$, with $D=47^2$ and $3^2$ respectively.

Run **check_intrinsic.py** with Python 3.10 or later. The small-range check computes its own prime and nonprime sums. The catalog comparisons read the published two-way and lower-triangular data. [Verifier](check_intrinsic.py) · [Lower cutoffs](../../cobertura_36t.json)

Compile **IntrinsicGCD.lean** with Lean 4.33.1, Mathlib and the compiled shared definitions, then **PrimeCrossing.lean** with the module for the single-step prime increment on the same search path. Each theorem prints its axiom report. [Shared definitions](../../BaseDaProva.lean) · [Prime increment](../../CorteDoFatorMaior.lean)
