# Separation from quarter multiples of the lower prime sum

Let \(Y=T(t)=C(B)\) be a triangular sum of the positive nonprimes through the nonprime \(B\), and let \(U=P(B)>0\) be the sum of the primes up to the same cutoff. For any integer \(j\), put \(D=4Y-jU\). The coefficient \(j\) may have any residue modulo four. In particular this tests the distances from \(Y\) to multiples of \(U/4\), including the half-integral and quarter-integral multiples. [Original conjecture](https://mathoverflow.net/questions/212985)

* Above \(B_0=45{,}500{,}000{,}000{,}000\), if \(|D|\le60\) then \(D\in\{0,4,12,24,40,60\}\), at every height.
* No such lower coincidence occurs for \(B_0<B\le\exp(1{,}000{,}005/4)\), including all six remaining differences.
* Consequently, among triples with \(|4P(p)-jP(B)|\le60\) for some integer \(j\), the only common value through this cutoff in \(B\) is 28. At all heights, 28 is the only triple that can have such a difference outside the six displayed values. The catalog has seven signed differences at 28 and one at the lower pair \(B=34,t=29\), which misses the upper prime sum by five. [Complete catalog](../../cobertura_36t.json) · [Continuous coverage](../cobertura/ThroughTenTo27.md)

## The integer coefficient

Write \(h=B-t\), \(J=B+t+1\) and \(g=\gcd(h,J)\). Since \(hJ=2U\) and \((J-h)^2=8Y+1\),
\[
h^2+J^2-(2D+1)=(j+2)hJ.
\]
Whenever \(j\ge0\) and \(-j<2D+1<j+4\), descent gives \(2D+1=g^2\), \(h=gF_m(n)\) and \(J=gF_{m+1}(n)\), where \(n=j+2\), \(m\ge1\), \(F_0=0,F_1=1,F_{m+1}=nF_m-F_{m-1}\). Lean checks this statement against the genuine prime and nonprime prefixes as `quarter_remainder`. [Lean source](../saltos-vieta/SmallSignedRemainders.lean) · [Axioms](../saltos-vieta/SmallSignedRemainders.log)

For \(|D|\le60\) and \(B>B_0\), the genuine prime-sum bounds give \(w-0.52<T(B)/U<w-0.50\) for \(w=\log B>31.4\), and \(U>B/2\). Hence \(n=4T(B)/U-2-D/U>121\). This puts the entire interval \(-60\le D\le60\) inside the descent interval. Since \(h,J\) have opposite parity, \(g\) is odd and \(1\le g\le11\). This proves the first assertion. [Explicit bounds](../sinal-exato/PotenciaPrimaInferior.md)

## Testing all four residues of the coefficient

Put \(z=(n+2)/4\), so \(T(B)/U=z+D/(4U)\). Now \(D\ge0\), hence
\[
 z+0.50<w<z+0.52+30/B,\qquad
 \frac{1}{z+30/B}<\frac{2U}{B^2}=\frac{1+1/B}{z+D/(4U)}
 \le \frac{1+1/B}{z}.
\]
In particular \(w>n/4+1\). Thus the stated cutoff in \(B\) forces \(n\le1{,}000{,}000\). The closed form of the recurrence gives
\[
 W_0=\log g+\log L+m\log\lambda,\qquad
 \lambda=\frac{n+\sqrt{n^2-4}}{2},\quad L=\frac{1+\lambda}{2\sqrt{n^2-4}},\quad
 w<W_0<w+1/B.
\]
The error here is bounded by the same Binet estimate for \(g\le89\), now used with \(g\le11\). For odd \(n\), modulo two the sequence \(F_m\) repeats \(0,1,1\). The index \(m\equiv1\bmod3\) would make \(h,J\) both odd and is excluded. [Binet error bound](RamosTriangulares.md)

The rational checker first uses
\[
 \log n-3/n^2<\log\lambda<\log n,\qquad
 -\log 2 <\log L<-\log 2+2/n .
\]
Indeed \(\lambda\ge n-2/n\), and \(1<2L<(1+1/n)/(1-4/n^2)<1+2/n\) for \(n\ge122\). In each block \(n=s+d\), \(0\le d<32\), it encloses \(\log n-\log s\) between \(d/s-(d/s)^2/2\) and \(d/s\). For each candidate it then uses the full Binet formula and rational logarithm intervals. The initial envelope contains 7,925 models, the refined one 7,894. The two explicit quartic bounds for the true prime sum exclude all 7,894. This checks the interval without writing out recurrence values with thousands of digits. [Rational verifier](check_quarters.py) · [Recorded counts](quarter-models.json)

An independent sweep of the closed form with 50-digit decimal arithmetic and padded endpoints reproduced all 7,894 refined candidates and zero survivors. Run both checks from this directory.

```sh
python3 -B check_quarters.py --check quarter-models.json
python3 -B check_quarters_decimal.py --check quarter-models.json
```

For \(B\le B_0\), the rows with \(U>0\) are checked by testing \(U\mid 4Y-D\) for \(-60\le D\le60\). At \(B=9\) they give \(-58,-41,-24,-7,10,27,44\). At \(B=34\) the sole difference is \(-20\). The row at \(B=1\) has \(U=0\) and does not meet any positive prime prefix. [Independent decimal sweep](check_quarters_decimal.py) · [All lower pairs and upper brackets](../../cobertura_36t.json)
