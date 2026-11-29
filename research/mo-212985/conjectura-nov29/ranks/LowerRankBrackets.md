# Four exact crossings in the number of nonprime summands

If a triangular number \(T(t)\) is also the prime prefix sum and the positive nonprime prefix sum with \(j\) nonprime terms, **28 is the only such common value for which the reduced denominator of \((2t+1)/j\) is at most 33**. At 28 this fraction is \(15/5=3\).

Let \(B\) be the last nonprime summand, \(C(B)=B(B+1)/2-P(B)\) and \(j=B-\pi(B)\), where \(P(B)\) is the sum of the primes through \(B\). At any candidate after the exhaustive search frontier write \((2t+1)/j=2+a/m\) in lowest terms. The rank bound gives \(a>0\) odd and \(m/a>233/8\). Thus if \(m\le33\), then \(a=1\) and \(m\) is one of \(30,31,32,33\). [Rank bound](RankMonotonicity.md) · [Exhaustive search below the frontier](../contraexemplo/README.md)

For each of these four values of \(m\), the sign of
\[
     E_m(B)=m^2(8C(B)+1)-(2m+1)^2j^2
\]
is the sign of \(\sqrt{8C(B)+1}/j-(2+1/m)\). The normalized quantity \(\sqrt{8C(B)+1}/j\) decreases strictly from \(j=2\) on. The two cutoffs on each row are consecutive integers and both are nonprime. Their opposite signs exclude equality at every rank \(j\ge2\). At \(j=1\) the normalized value is 3. [Proof of strict decrease](RankMonotonicity.md)

| \(m\) | First cutoff \(B\) | Factors of \(B,B+1\) respectively | \(E_m(B)\) | \(E_m(B+1)\) |
| ---: | ---: | ---: | ---: | ---: |
| 30 | 106072421227829 | 7, 2 | 68180013274275 | −349591762927936 |
| 31 | 287900583989534 | 2, 3 | 579509868553984 | −554921312597279 |
| 32 | 781492690678474 | 2, 5 | 1408208087546679 | −1672484115896196 |
| 33 | 2121512786766769 | 11, 2 | 2780027433257337 | −5586513544876048 |

The locator used Gourdon's algorithm for the prime counts, Deléglise–Rivat for prime sums and a short prime sieve around each crossing. The verification used Deléglise–Rivat for the counts and Lagarias–Miller–Odlyzko for the sums. The latter was run at both endpoints on each row. The replay below evaluates it at the first endpoint and derives the second count and sum using the integers in the certified gap. Lean independently checks the eight signs from the recorded input statistics. [Exact counts, sums and signs](crossings.json) · [Locator and verifier](rank_crossings.py) · [Lean arithmetic](RankArithmetic.lean)

Run the following command in this directory, supplying paths to the primecount and primesum executables.

~~~sh
python3 -B rank_crossings.py --primecount "$PC" --primesum "$PS" --certificate crossings.json
~~~
