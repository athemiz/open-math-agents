# Uniqueness through 83,556,903,507,072,345

The intersection of the three sets in the official MathOverflow 212985 statement, restricted to integers at most **83,556,903,507,072,345**, is exactly $\{28\}$. The witnesses for 28 have cutoffs 7 for all positive integers, 9 for the nonprimes and 11 for the primes. The preceding formal bound was 44,067,383,554,687,502. The unrestricted conjecture remains open. [Official statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-212985.lean) · [Bounded theorem](fifth-boundary/CertificadoAposQuinto.lean) · [Independent import](fifth-boundary/AuditarCertificadoAposQuinto.lean)

Write $T(t)=t(t+1)/2$, $P(p)$ for the sum of primes through $p$, and $C(B)=T(B)-P(B)$. The first triangular nonprime sum after the previous formal interval is

$$
C(419{,}791{,}181)=T(408{,}795{,}555)=83{,}556{,}903{,}098{,}276{,}790.
$$

The lower certificate covers every nonprime cutoff from 305,000,000 through 419,791,180 and proves that none gives a triangular number. The next cutoff is $31\cdot13{,}541{,}651$. This triangular value also appears in the published sequence of two-way coincidences. A separate sieve of Eratosthenes starting at 1 checks the prime counts and prime sums at all 55 new part boundaries. [OEIS A154588](https://oeis.org/A154588) · [Lower proof](lower-fifth/LimiteInferiorQuintoEncontro.lean) · [Reproduction and certificate manifest](lower-fifth/README.md) · [Independent enumeration](lower-fifth/direct.json)

The candidate lies strictly between the prime sum immediately before the prime 1,865,955,979 and the sum including that prime.

$$
83{,}556{,}901{,}515{,}416{,}546
<
83{,}556{,}903{,}098{,}276{,}790
<
83{,}556{,}903{,}381{,}372{,}525 .
$$

The distances are 1,582,860,244 below and 283,095,735 above. The upper proof evaluates the terminal prime sum using a Meissel sieve and certifies primality at the terminal cutoff. Monotonicity of the prime prefixes then excludes the candidate. [Prime sum and bracket](upper-fifth/FifthUpper.lean) · [Prime-step proof](upper-fifth/FifthPrimeGap.lean)

The next triangular number is $T(408{,}795{,}556)=83{,}556{,}903{,}507{,}072{,}346$, giving the stated inclusive limit. The transfer uses the original integer-valued sets, including negative cutoffs, and monotonicity of their sums. The independent computational search covers a larger interval. [Transfer proof](fifth-boundary/ExtensaoAteQuinto.lean) · [Final axiom audit](fifth-boundary/AuditarCertificadoAposQuinto.log) · [Computational coverage](ContinuousCoverage36200.md)

## Reproduction

Rebuild the preceding formal interval and the new lower and upper certificates. With the local research modules under `work`, run the following command from the project root to check the transfer, both bounds and the independent import. [Previous interval](SingletonThrough305Million.md) · [Lower build](lower-fifth/README.md) · [Upper build](upper-fifth/Reproduction.md)

~~~powershell
& ./work/fifth-boundary/build.ps1 -Modules ExtensaoAteQuinto,CertificadoAntesDoQuinto,CertificadoAposQuinto,AuditarCertificadoAposQuinto
~~~
