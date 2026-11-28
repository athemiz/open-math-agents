# A false positive for the divisor test at the last prime

For a prime \(p\), let \(Y=P(p)\), let \(B\) be the first index with \(C(B)\ge Y\), and set \(U=P(B)\). At a triple equality, write \(h=B-t>0\), \(J=B+t+1\). The identity \(hJ=2U\) confines \(h\) to the interval

\[
 \left\lceil\frac{2U}{2B+1}\right\rceil\le h\le
 \left\lfloor\frac{2U}{B+1}\right\rfloor .
\]

The integer \(h\) divides \(2U\), has opposite parity to \(J\), and satisfies \(p\mid F(h)\), where

\[
 F(h)=h^4-(8Y+4U+1)h^2+4U^2
     =h^2\big((J-h)^2-(8Y+1)\big).
\]

For every odd prime through \(10^9\), precisely two primes pass the divisor, interval, parity and first-power tests. The prime 11 gives the genuine value 28. The other is **34,059,983**.

| Quantity at the false positive | Exact value |
|---|---:|
| \(Y=P(p)\) | 34,466,890,104,765 |
| \(B\) | 8,585,108 |
| \(U=P(B)\) | 2,385,146,568,714 |
| Interval for \(h\) | 277,824 to 555,647 |
| \(h,J\) | 462,644 and 10,310,937 |
| \(F(h)/h^2\) | \(-5,247,984\,p\) |
| Excess of the first triangular sum at or above \(Y\) | 4,623,438 |
| Excess \(C(B)-Y\) | 7,304,907 |

The counterexample concerns the modular test. It also passes the parity requirement and both modular square tests, yet misses both target equalities. Its nonzero excesses and the failure of the test modulo \(p^2\) are certified in Lean, including the actual prime sums at the terminal and lower endpoints. Build the earlier hundred-trillion modules first. [Lean proof](FalsoSobreviventeLacuna.lean) · [Build prerequisites](HundredTrillion.md)

Here \(p<4B+2\). In the part of the search where \(p>4B+2\), every divisor in the interval has \(0<J-h<p/2\). Its value must be the smaller absolute square root of \(8Y+1\) modulo \(p\). If that root is \(r\), then \(h(h+r)=2U\), so at most one divisor can pass and factorization is unnecessary. The one-billion search found no false positive in this subrange. The behavior of the first-power test at arbitrarily large endpoints remains open.

If \(2B+1<p\), a divisor in the stated interval satisfying \(p^2\mid F(h)\) does certify an exact hit. Here \(0<h<p\), and both \((J-h)^2\) and \(8Y+1\) are less than \(p^2\), since \(Y\le T(B)\). Congruence forces equality. The odd root \(J-h\) makes \(T((J-h-1)/2)=Y\) and \(T((J+h-1)/2)=Y+U\). The lower endpoint is determined by \(T(B-1)<Y+U\le T(B)\). Lean verifies the equivalence in both directions and proves that \(2B+1<p\) holds for every \(p\ge2^{23}\). A size condition on the reconstructed index makes the first-power test sufficient as well. [Exact squared-modulus theorem](ExatidaoDaLacuna.lean) · [First-power window and its scope](FirstPowerWindow.md)

To reproduce the finite count, compile the Go program and run it on both intervals. It checks all primes in order and computes the lower index and both running prefix sums. The Python program independently checks the small range and the example at 832,747, where even the divisor interval already rules out a hit. [Go scanner](buscar_falso_da_lacuna.go) · [Python verifier](testar_lacuna_modulo_primo.py)

~~~sh
go build -o gap-filter buscar_falso_da_lacuna.go
./gap-filter -low 2 -limit 33554432
./gap-filter -low 33554432 -limit 1000000000
~~~
