# The predecessor prime characterizes 28 among triangular prime sums

Suppose that \(p\) is prime, that \(q\) is the largest prime strictly below \(p\), and that the sum of all primes through \(p\) is triangular, say \(P(p)=T(t)\). Then

\[
q\mid P(p)\quad\Longleftrightarrow\quad p=11.
\]

In that case \(q=7\), \(t=7\), and \(P(p)=28\). The number 28 also occurs as the nonprime prefix ending at 9. The characterization itself uses only the prime prefix and its triangularity. Both directions and the exact indices are checked in Lean. [Formal proof](PrimoAnteriorDaSomaTriangular.lean)

For \(p\ge1,000\), the verified inequality \(250P(p)\le27p^2\) gives \(2(t+1)<p\). In fact, \(2(t+1)\ge p\) would imply
\[
125p(p-2)\le500t(t+1)=1000P(p)\le108p^2,
\]
which implies \(17p\le250\). Bertrand's postulate at \((p-1)/2\) provides a prime above \((p-1)/2\) and below \(p\), so the actual predecessor \(q\) also exceeds \((p-1)/2\). Both positive factors \(t,t+1\) of \(2P(p)\) are smaller than \(q\). Therefore \(q\) cannot divide \(P(p)\). [Certified prime-sum bound](CotaFinaDaRoda.lean)

Below 1,000 a kernel-checked scan tracks the last prime, the cumulative sum, and every divisibility test. There are 168 primes. The only prime with a predecessor that divides its sum is 11, even before testing triangularity. The independent Python sieve tests this base case and the larger control \(P(8269)=3,982,766=482\cdot8263\), where 8263 is the preceding prime. That value lies strictly between \(T(2821)=3,980,431\) and \(T(2822)=3,983,253\). [Reproducible sieve](aggregate234_previous_prime_check.py) · [Computed values](previous_prime_of_triangular_sum.json)

The lower sequence gives a separate characterization. When \(C(B)\) is triangular and its **last** lower prime divides it, the value must also be 28. These results exclude two classes of further overlaps in every range. The remaining case has both primes coprime to the common value. [Lower characterization](LastPrimeOfATriangularNonprimeSum.md)
