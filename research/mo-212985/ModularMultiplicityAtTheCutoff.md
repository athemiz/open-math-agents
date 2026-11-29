# A uniform denominator bound at a single coincidence

Let \(P(x)\) denote the sum of the primes up to \(x\), let \(\pi(x)\) count them, let \(T(t)=t(t+1)/2\), and let \(C(B)=T(B)-P(B)\). There is an absolute \(c>0\) such that every sufficiently large \(T(t)=C(B)\), with \(j=B-\pi(B)\), satisfies
\[
 \log\frac{B}{\gcd(B,t,j)}
 \ \ge\ c\frac{(\log\log B)^{3/2}}{\sqrt{\log\log\log B}}. \tag{1}
\]
The estimate also holds with \(t+1\) in place of \(t\). It applies to an individual hypothetical counterexample to the three-sequence conjecture, regardless of its distance from any other coincidence. The previous denominator argument gave the exponents \(5/4\) and \(1/4\), respectively, in this expression. The improvement comes from bounding an order of vanishing by a quadratic function of the auxiliary degree.

There is a version for the actual sum \(S=P(p)-P(B)\) of the primes strictly above \(B\) and up through the terminal prime \(p\) at a full coincidence \(T(t)=C(B)=P(p)\). Write \(g_0=\gcd(2t+1,2B+1)\) and \(M=(8S+1)/g_0^2\). Then \(M\) is an integer and
\[
 \log\left(\sqrt M\,\frac{g_0}{\gcd(g_0,\pi(B))}\right)
 \ \ge\ c\frac{(\log\log B)^{3/2}}{\sqrt{\log\log\log B}}. \tag{2}
\]
Thus a small primitive norm and a small factor of \(g_0\) remaining after cancellation against the lower prime count cannot occur together. All sufficiently large genuine hits must pass this test. The case \(g_0=1\) can satisfy the inequality at arbitrarily large heights.

The same method gives an explicit form of separation for approximate coincidences. Write \(Z=\log\log n\) and \(q=(2n+1)/\gcd(2n+1,2t+1,\pi(n))\). For sufficiently large \(n\), if \(q<\exp(cZ^{3/2}/\sqrt{\log Z})\), then
\[
 \min\{|T(t)-C(n)|,\,|T(t)-P(n)|\}>n^2\exp(-C Z^2/\log Z) . \tag{6}
\]
Here \(c,C>0\) are absolute constants. This excludes whole intervals of triangular values for indices with the indicated common divisor.

## The modular order bound

Work first with formal power series over \(\mathbb Z[1/2]\)
\[
 A(z)=\sum_{m\ge1}(m-1)!\,z^m,\qquad
 V(z)=\sum_{m\ge1}2^{1-m}(m-1)!\,z^m.
\]
If \(Q(X,Y)\) is a primitive integer polynomial of degree at most \(d\) in each variable, \(d\ge2\), then
\[
                    \operatorname{ord}_z Q(A,V)\le4d^2. \tag{3}
\]
Choose an odd prime \(d<\ell\le2d\) by Bertrand's postulate. Modulo \(\ell\) both series are polynomials of degree \(\ell\). Their leading coefficients coincide by Fermat's theorem. At degree \(\ell-1\), the coefficient of \(V-A\) is \((2^{2-\ell}-1)(\ell-2)!\equiv(\ell-2)!\ne0\). Thus the reduction of \(V-A\) has degree \(\ell-1\).

Over \(\mathbb F_\ell\), \(Q(X,X+Y)\ne0\), since the substitution is invertible and primitivity ensures that \(Q\) survives reduction. Its degree in \(Y\) is still at most \(d\). Substituting \((A,V-A)\), the monomial with exponents \(i,j\) and nonzero coefficient has degree \(\ell i+(\ell-1)j\). These degrees are distinct because the residue modulo \(\ell\) determines \(j\) in \(0\le j\le d<\ell\), and then the degree determines \(i\). The highest term survives. On the other hand \(Q(A,V)\) modulo \(\ell\) has degree at most \(2d\ell\), using the original coordinates. A coefficient at or before that degree therefore survives in characteristic zero. This proves (3). Its order in \(d\) is sharp up to a constant, since linear algebra in \((d+1)^2\) columns produces a nonzero polynomial whose first \((d+1)^2-1\) coefficients vanish. Lean verifies the nonzero coefficient through \(4d^2\) over the prime field for the two actual reduced factorial series. The analytic and rational-approximation arguments below are proofs on paper. [Lean reduction and coefficient bound](SeriesFatoriaisModuloPrimo.lean) · [Lean degree argument](IndependenciaPorGraus.lean) · [Independent finite checks](check_cutoff_multiplicity.py)

## An auxiliary polynomial of controlled height

Put \(N=(d+1)^2\) and \(K=\lfloor N/2\rfloor\). Form the matrix with one column per monomial \(A^i V^j\), \(0\le i,j\le d\), and one row for each degree \(0\le m<K\). Multiply row \(m\) by \(2^m\). All its entries are integers of absolute value at most \(C=4^K K!\), since a coefficient sums at most \(2^m\) ordered compositions and the product of the factorials in each is at most \(m!\).

Take integer coefficient vectors in \([0,H]^N\) with \(H=4NC+2\). The at most \((2NCH+1)^K\) images are fewer than the \((H+1)^N\) vectors, since \(2K\le N\). Subtract two with the same image and remove their common coefficient divisor. The resulting primitive nonzero \(Q\) has height at most \(H\). Writing \(\nu=\operatorname{ord}_zQ(A,V)\), we have
\[
     K\le\nu\le4d^2,\qquad \log(2H)=O(d^2\log(2d)).
\]
The first nonzero coefficient, denoted by \(c_\nu\), has absolute value at least \(2^{-\nu}\) because its denominator divides \(2^\nu\).

## Comparing the series with the actual prime prefixes

For a large integer \(n\), put \(w=\log n,\ Z=\log w\) and \(U(w)=e^{-w}\operatorname{li}(e^w)\). The prime number theorem with remainder, followed by partial summation, gives
\[
 \pi(n)/n=U(w)+O(e^{-c_1\sqrt w}),\qquad
 2P(n)/n^2=2U(2w)+O(e^{-c_1\sqrt w}).
\]
For the second estimate use \(P(n)=n\pi(n)-\int_2^n\pi(y)\,dy\), and split the error integral at \(\sqrt n\). The main term is \(\operatorname{li}(n^2)+O(1)\). [Fiori, Kadiri and Swidinsky, prime-counting error](https://arxiv.org/abs/2206.12557)

Let \(\alpha,\beta\) be rational numbers within \(5/n\), respectively, of these two normalized quantities. For \(1\le m\le w/10\), write \(A_m,V_m\) for the truncations through degree \(m\). Both coordinate errors after substitution at \(1/w\) are
\[
 O\bigl(2m!w^{-m-1}+e^{-c_2\sqrt w}\bigr).
\]
Indeed the main part of \(U(w)\) is \(\int_0^{w/2}e^{-s}/(w-s)\,ds\). Expand the denominator by the finite geometric identity. The tail of the integral for the \(j\)-th moment when extended to infinity is at most \(e^{-w/4}2^{j+1}j!\), which costs \(O(e^{-w/4})\) in the normalized sum. The original lower part is \(O(e^{-w/2})\). The same estimates at \(2w\) yield \(V_m\).

Take \(m=\nu\). On the complex disk \(|z|\le1/(2(m+1))\), both truncations have modulus at most 1 by the factorial coefficient bounds. Hence \(Q(A_m,V_m)\) is bounded there by \(NH\). Its Taylor series starts with \(c_m z^m\). At \(1/w\), Cauchy's coefficient bound and summation of a geometric tail bound the error after this term by \(2NH[2(m+1)/w]^{m+1}\), for \(w\ge4(m+1)\). Replacing \(A_m,V_m\) by \(\alpha,\beta\) costs at most \(2NdH\) times the maximal coordinate error, by the mean value bound on the unit square.

There is an absolute \(C_0\) such that if \(Z\ge C_0 d^2\log(2d)\), the two errors together are less than \(\tfrac12\,2^{-m}w^{-m}\). Indeed the logarithm of every factor multiplying \(w^{-m-1}\), including \(2^m\), is \(O(d^2\log(2d))\). Also \(mZ+\log(2^m NdH)=O(Z^2)\) in this range and \(\sqrt w=e^{Z/2}\). Finally \(|c_m|\le NH[2(m+1)]^m\). Increasing \(C_0\) as needed gives
\[
                    0<|Q(\alpha,\beta)|\le w^{-m+1}. \tag{4}
\]
The disk argument concerns finite polynomials, so it requires no convergence of the original formal series.

If \(q\alpha\) and \(q^2\beta\) are integers, then \(q^{3d}Q(\alpha,\beta)\) is a nonzero integer. By (4), \(3d\log q\ge(m-1)Z\). Choose \(d=\lfloor c_3\sqrt{Z/\log Z}\rfloor\) with sufficiently small positive absolute \(c_3\). We obtain, uniformly for all such rationals,
\[
                 \log q\gg Z^{3/2}/\sqrt{\log Z}. \tag{5}
\]

## Application to the two endpoints

At \(n=B\) take \(\alpha=\pi(B)/B\) and \(\beta=1-(t/B)^2\). The identity \(2P(B)=B(B+1)-t(t+1)\) puts \(\beta\) within \(1/B\) of \(2P(B)/B^2\). These rationals have the required denominators for \(q=B/\gcd(B,t,j)\). Using \(t+1\) instead changes the discrepancy to \((B+t+1)/B^2\le 3/B\). This proves (1) for both choices.

For centered indices put \(q_n=(2n+1)/\gcd(2n+1,2t+1,\pi(n))\) and \(\alpha=2\pi(n)/(2n+1)\). At \(n=B\) use \(\beta=1-((2t+1)/(2B+1))^2=8P(B)/(2B+1)^2\). At the upper \(n=p\) use \(\beta=((2t+1)/(2p+1))^2=(8P(p)+1)/(2p+1)^2\). In each case \(q_n\alpha,q_n^2\beta\) are integers and both discrepancies are at most \(5/n\), using \(P(n)\le n(n+1)/2\). Consequently (5) applies at **both** endpoints with their actual prime counts.

At a triple, \(8S+1=2(2t+1)^2-(2B+1)^2\), so \(g_0^2\mid 8S+1\). Also \(S=T(B)-2P(B)\sim B^2/2\). The expression inside the logarithm in (2) equals \(q_B\sqrt{8S+1}/(2B+1)\), whose ratio to \(q_B\) tends to one. This gives (2) after adjusting the constant. The argument leaves open the existence of a further hit with large reduced denominators.

To prove (6), retain the same degree \(d=\lfloor c_3\sqrt{Z/\log Z}\rfloor\). The proof of (4) still works if each rational input differs from its true prime quantity by \(\delta=\exp(-C_4Z^2/\log Z)\). Indeed \(m\le4d^2\), and \(2NdH\delta\) is smaller than one quarter of \(2^{-m}w^{-m}\) for sufficiently large fixed \(C_4\). Enlarge \(C_0\) in the previous estimates to retain the other quarter. If either difference on the left of (6) were at most \(n^2\exp(-2C_4 Z^2/\log Z)\), take the corresponding centered \(\beta\) from above. Its discrepancy from \(2P(n)/n^2\) is at most \(5/n+8n^2\exp(-2C_4 Z^2/\log Z)/(2n+1)^2<\delta\) for large \(n\). The discrepancy of the centered \(\alpha\) is at most \(1/n\). This would imply (5) with this \(q\), proving (6) with adjusted constants.
