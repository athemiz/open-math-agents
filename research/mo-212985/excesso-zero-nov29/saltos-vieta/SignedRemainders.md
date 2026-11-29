# Signed remainders at a genuine triangular nonprime prefix

Let \(Y=T(t)=C(B)\), \(U=P(B)>0\), \(h=B-t\), \(J=B+t+1\) and \(g=\gcd(h,J)\). A signed remainder means any representation \(Y=kU+r\) with integer \(k,r\). Then
\[
 2|r|\le k\quad\Longrightarrow\quad 8r+1=g^2 .
\]
In particular such a remainder is nonnegative and triangular, and its value is determined by the actual lower cutoff and triangular index. The Lean theorem uses the genuine prime and nonprime sums in the official statement. At a triple, \(Y\) can also be read as the genuine upper prime sum \(P(p)\). [Lean proof](SmallSignedRemainders.lean) · [Axiom report](SmallSignedRemainders.log)

Two congruences characterize the known solution at every height. Among positive triangular nonprime prefixes with \(P(B)>0\), the only one satisfying either \(Y\equiv -6\pmod {P(B)}\) or \(Y\equiv11\pmod {P(B)}\) is \(Y=28\) at \(B=9\). Both congruences hold there, since \(P(9)=17\). This conclusion already holds for the lower coincidence before testing whether its value is a prime prefix.

## The descent and its endpoints

Put \(K=8r+1\) and \(n=4k+2\). The identities \(hJ=2U\) and \((J-h)^2=8Y+1\) give \(h^2+J^2-K=nhJ\). More generally let positive integers \(x\le y\) satisfy \(x^2+y^2-K=nxy\), with integral \(n\ge2\) and \(2-n<K<2+n\). Set \(z=nx-y\). Then
\[
 yz=x^2-K,\qquad (y-x)(z-x)=(2-n)x^2-K<0 .
\]
Thus \(z<x\). If \(z\le-1\) then \(y\ge n+1\) and \(K=x^2-yz\ge n+2\), contradicting the other strict bound. If \(z>0\), the pair \((z,x)\) satisfies the same equation and has the same common divisors. Descent on \(x\) ends at \(z=0\), where \(K=x^2\) and \(y=nx\), proving \(K=\gcd(x,y)^2\). In general the endpoints are sharp. The pair \((1,1)\) has \(K=2-n\) and \((1,n+1)\) has \(K=2+n\); neither equals the square of its gcd for \(n\ge2\). Substitution of \(K=8r+1\) and \(n=4k+2\) gives the signed-remainder criterion, including the case \(k=0\). The gcd is odd since \(h,J\) have opposite parity. Writing it as \(2s+1\) gives \(r=T(s)\).

The reverse steps give a specific pair for every possible descent length. Set \(F_0=0\), \(F_1=1\) and \(F_{j+1}=nF_j-F_{j-1}\). Then \((h,J)=g(F_m,F_{m+1})\) for some \(m\ge1\). For example \(P(3)=C(4)=5\) has \(U=5\), \(k=1\), \(r=0\). Triangularity would force \(g=1\), \(n=6\). The first two candidate cutoffs \((F_m+F_{m+1}-1)/2\) are 3 and 20. The recurrence is increasing, so it excludes the actual cutoff 4. The unrestricted prime/nonprime intersections can also have large signed remainders. [Archived intersections](../../auditoria_normas_a154587.json)

## Fixed signed classes

The same descent also gives a gap around a distinguished remainder for **every** genuine lower hit. Put \(r_0=(g^2-1)/8\). For any \(Y=kU+r\) with \(k\ge0\),
\[
 r=r_0\quad\text{or}\quad
 |r-r_0|\ge g^2\big(\lfloor k/2\rfloor+1\big).
\]
Indeed \(g^2\mid U\) because \(g\) is odd and \(hJ=2U\). The odd number \((J-h)/g\) squares to 1 modulo 8. Thus \((Y-r_0)/g^2\) and \(z=(r-r_0)/g^2\) are integers. Divide the descent equation by \(g^2\). The coprime coordinates \(h/g,J/g\) give constant \(8z+1\) and the same coefficient \(4k+2\). If \(2|z|\le k\), this constant must be 1, hence \(z=0\). The alternative gives exactly the displayed gap. The primitive implication is checked by Lean as `primitive_gap`. [Formal proof](SmallSignedRemainders.lean)

For \(B>B_*=36{,}200{,}000{,}000{,}000\), write \(w=\log B>31.2\). The explicit prime-sum bounds give \(T(B)/U>w-0.52\) and \(U>B\). If \(|A|\le15\) and \(U\mid Y-A\), then
\[
 k=\frac{Y-A}{U}=\frac{T(B)}{U}-1-\frac AU > 31.2-1.52-0.01>29 .
\]
Thus \(k\ge30\) and \(8A+1=g^2\). The only permissible representatives in this interval are \(0,1,3,6,10,15\). The exhaustive lower catalog through \(B_*\) contains 21 pairs, including one with \(U=0\). Of the other twenty, only \(B=9\) admits any representative in \([-15,15]\), precisely \(-6\) and 11. It follows that every nontriangular class in this interval is empty at every height apart from these two classes at 28. [Explicit inequalities](../sinal-exato/PotenciaPrimaInferior.md) · [Lower catalog](../../cobertura_36t.json) · [Coverage](../../ContinuousCoverage36200.md) · [Numerical check](check_remainders.py)

For any fixed nontriangular integer \(A\), every positive lower hit with \(U\mid Y-A\) satisfies the effective bound \(B\le\max(B_*,e^{2|A|+3})\). Indeed above that bound \(|A|<U\), and \(k>w-2.52>2|A|\), which would force \(A\) triangular. For the fixed triangular representative 28 a separate descent using its smaller admissible seeds and the prime divisors of Lucas sequences gives further restrictions. [Divisibility of the gap from 28](../fatores-distintos/DivisibilityByTheLowerPrimeSum.md)

## Quarter multiples

The same descent applies when the coefficient of \(U\) in \(Y\) is a half-integer or quarter-integer. Lean checks the corresponding signed difference \(4Y-jU\) directly in the theorem `quarter_remainder`. A separate calculation covers all four residues of \(j\) and all differences up to 60 in absolute value. [Quarter multiples of the lower prime sum](../ramos-vieta/QuarterMultiples.md)

## Prime factors at the lower cutoff

There is a stronger pointwise conclusion on the prime factors themselves. The explicit descent through all signed representatives \(|A|\le1000\) proves \(8A+1=g^2\) above \(B_*\) even when \(2|A|>k\). Therefore any second triple with such a representative has \(g\le89\). Write \(h=g u\), \(J=g v\), \(u\le v\), \(\gcd(u,v)=1\). For any representation \(U=M\ell^a\) with \(\ell\) prime, at least one of \(u,v\) is coprime to \(\ell\). That factor divides \(2M\), since \(uv\mid2M\ell^a\). Consequently \(M\ge u/2=h/(2g)>B/(4g\log B)\), using the genuine lower prime-sum bound. The arithmetic step is `primitive_cofactor` in Lean. Since the continuous search forces \(B>45.5\cdot10^{12}\), **\(M>4{,}000{,}000{,}000\)**, for every choice of prime and exponent. Here \(B/\log B\) is increasing, \(\log(45.5\cdot10^{12})<31.5\), and \(45.5\cdot10^{12}>4\cdot89\cdot31.5\cdot4{,}000{,}000{,}000\). The short checker verifies the exponential inequality using seventy-one positive Taylor terms. Equivalently, 28 is the only triple with any representative in this signed range and \(U=M\ell^a\) for \(M\le4\) billion, at any exponent or height. [All signed classes through 1,000](../restos-finitos/RestosAteMil.md) · [Continuous search](../cobertura/ThroughTenTo27.md) · [Cofactor lemma](SmallSignedRemainders.lean)

For \(|A|\le1000\), the direct check of the remaining triangular branches gives the stronger necessary inequality \(\log B>500003/2\) for any second triple in these classes. The same cofactor argument then gives \(M>\exp(500003/2)/(356\cdot500003/2)\). For nontriangular signed classes one can reduce every fixed integer \(A\) to finitely many exact prefix checks, without an initial bound on \(B\). [Triangular branches](../ramos-vieta/RamosTriangulares.md) · [Finite reduction for arbitrary nontriangular classes](../restos-finitos/ArbitrarySignedClass.md)

## Counting cutoffs

As \(X\to\infty\), the number of genuine lower hits \(B\le X\) admitting **any** signed remainder with \(2|r|\le k\) is
\[
 \ll (\log X)^{1/2}\exp\!\left(O\big((\log\log X)^{3/4}(\log\log\log X)^{1/4}\big)\right).
\]
For each fixed \(r\) the factor \((\log X)^{1/2}\) can be dropped. To see this, work at large heights. We have \(k\asymp\log B\), since \(k(1-1/(2U))\le Y/U\le k(1+1/(2U))\), and \(g\ll\sqrt n\). Let \(W\) be the increasing inverse of \(w\mapsto e^{2w}/(2\operatorname{li}(e^{2w}))\). As \((n+2)/4=T(B)/U-r/U\), the prime-sum estimate gives
\[
 \log B=W((n+2)/4)+O(e^{-c\sqrt n}).
\]
The error is uniform in the allowed representatives, as \(|r|/U\ll(\log B)/U\). For \(n>2\) put \(\lambda=(n+\sqrt{n^2-4})/2\) and \(L(n)=(1+\lambda)/(2\sqrt{n^2-4})\). The recurrence gives
\[
 B+1/2=gL(n)\lambda^m(1-\lambda^{-2m-1}) .
\]
Here \(\lambda^m\gg B/g\), so the exponentially small error above absorbs the resulting logarithmic corrections. For the observed rational ordinate \(s=n/m\) use the smooth model
\[
 G_g(n)=\frac{n\log\lambda}{W((n+2)/4)-\log g-\log L(n)} .
\]
The error is \(O(e^{-c'\sqrt n})\), and the denominator of \(s\) is at most \(m\ll n\). For fixed \(g\), the pair \((n,s)\) recovers \(m\) and \(B\). In each octave \(Z\le n<2Z\) the smooth centered ordinate on \(n=Ze^\tau\) is \(G_g(n)-4\log Z=4\tau+O((\log Z)^2/Z)\), uniformly on a fixed complex neighborhood of \([0,\log2]\) for \(1\le g\ll\sqrt{2Z}\). Indeed \(W((n+2)/4)=n/4+O(1)\), \(L(n)=1/2+O(1/n)\), \(\log\lambda=\log n+O(n^{-2})\) there with the positive-real branches.

These are the integer abscissas, rational heights, model slope and complex bounds in the determinant argument for common-base factors. Its smooth determinant error is multiplied here by another \(O(\log Z)\), absorbed by its existing degree choice. For each \(g\) it gives at most \(\exp(O((\log Z)^{3/4}(\log\log Z)^{1/4}))\) cutoffs in this octave, uniformly in the admissible \(g\). There are \(O(\sqrt Z)\) choices for \(g\), or at most one when \(r\) is fixed. Summing up to \(n\ll\log X\) proves both estimates. An isolated triple with a large signed remainder is outside this count. [Determinant proof and rational height separation](../sinal-exato/PowersAtOneLowerCut.md)
