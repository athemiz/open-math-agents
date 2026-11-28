# A power-of-two interval sum would have at least 378 digits

Suppose \(Y=P(p)=T(t)=C(B)\), with \(p\) the last prime, \(B\) the last nonprime, \(T(n)=n(n+1)/2\), \(P(n)\) the sum of primes through \(n\), and \(C(n)=T(n)-P(n)\). If
\[
S=\sum_{B<q\le p,\ q\ {\rm prime}}q=2^e,
\]
then **\(e\equiv1\pmod4\) and \(e\ge1253\)**, so \(S\ge2^{1253}\) has at least 378 decimal digits. We also excluded 45 individually specified exponents beyond this consecutive range. The first exponent outside the consecutive exclusion is 1253; no solution is asserted for it. In the known triple \(Y=28\) the interval contains just the prime 11. A prospective second triple can have an interval sum with an odd prime factor. [Exponent restriction in Lean](ExpoenteDiadicoOficial.lean) · [List of the 336 exponents checked](dyadic_norm_angular_records.json)

The finite analysis below uses rational inequalities and certified prime factors. The computation through exponent 1249 has two independent implementations. The previously established proof that \(e\equiv1\pmod4\) and \(e\ge9\) uses the true prime and nonprime prefixes in Lean. The larger numerical bound combines that theorem with the computations and prime-sum estimates described here.

## Necessary conditions on the two unknown endpoints

For every possible later hit \(B>B_0=36\cdot10^{12}\), and if \(L=\log B,\ Z=T(B)/P(B)\) then \(L-0.52<Z<L-0.50\). In particular \(Z>30\) and \(S=T(B)-2P(B)>(14/15)T(B)>2^{88}\). We therefore start at \(e=89\). [Continuous search](ContinuousCoverage.md) · [Derivation of the bounds on \(Z\)](PrimitiveCofactor.md)

Put \(k=e+3,\ N=2^k+1,\ s=B-t,\ z=2s,\ u=2B-4s+1\). From the true equality \(S=2T(t)-T(B)\) we obtain
\[
u^2-2z^2=N,\qquad B=(u+2z-1)/2,\qquad t=(u+z-1)/2.
\]
The formula \(s(2B+1-s)=B(B+1)/Z\) gives \(B/(2L)<s<B/60\); in particular \(0<3z<u\). Given any pair in that cone, the putative lower prime sum is prescribed as \(P(B)=T(B)-T(t)\). The two-sided bounds of Axler require
\[
f_{3/10}(1/L)<\frac{B(B+1)-t(t+1)}{B^2}<f_{53/40}(1/L),\quad
f_c(x)=x+x^2/2+x^3/2+cx^4.
\]
Thus a failed bound excludes an individual pair even when the prime sum itself is too large to compute. Logarithms are enclosed with rational remainders using the series for \(2\operatorname{atanh}x\) and reduction of the mantissa to \([1,2)\). The program uses an outward-rounded necessary interval throughout. [Axler, Theorems 1.1 and 1.2](https://www.numdam.org/article/JTNB_2019__31_2_293_0.pdf) · [Bounds on the index gap](TwoIndexTriangularWindow.md)

## Enumeration in the quadratic integer ring

The ring \(\mathbb Z[\sqrt2]\) is Euclidean in the absolute norm. To divide, round each rational coordinate of the quotient to the nearest integer. For coordinate errors of modulus at most \(1/2\), the absolute norm is at most \(1/2\). Its positive units of norm one are the powers of \(3+2\sqrt2\), the least such unit above one. Indeed \(a^2-2b^2=1\) has no positive solution with \(b=1\), and \(a=3,b=2\) attains the minimum. Signs and powers of this unit give a unique representative with \(u>0,\ -u<2z<u\) for each class of elements of norm \(N\). Equality on a boundary is impossible here because \(N\) and \(u\) are odd.

Since \(4\mid k\), write \(v=2^{k/4}\). The identity \((v^2+1)^2-2v^2=N\) gives a square root of 2 modulo every odd prime \(\ell\mid N\) by division by \(v\). The two prime ideals over \(\ell\) are conjugate. A Euclidean gcd of \(\ell\) and this root plus \(\sqrt2\) gives a generator, whose absolute norm is independently checked to be \(\ell\). Its sign of norm can be changed using \(1+\sqrt2\). If \(\ell^m\parallel N\), the class chooses how many of the \(m\) factors go to each conjugate prime. Unique factorization now gives exactly \(\prod_{\ell^m\parallel N}(m+1)\) classes, including the solutions whose coordinates have a common divisor.

For every one of the 291 exponents \(89,93,\ldots,1249\), we enumerated all these classes: **3,525,928** in total. There were **1,025,136** representatives with \(z>0\) even and \(3z<u\). No pair in the remaining range passed the prime-sum bounds. A separate implementation obtained every pair in the cone through modular roots, the Chinese remainder theorem and continued fractions. It compared the counts and candidate lists at every exponent and also tested the prime-sum bounds on the small endpoint outside the required search range. A third enumeration using PARI's norm solver independently recovered the same 2,309 cone representatives for \(89\le e\le253\). [Enumeration by prime factors in the ring](enumerate_dyadic_interval_norms.py) · [Class counts](dyadic_norm_classes_through_1249.json) · [Independent CRT and convergent verifier](auditar_normas_diadicas_crt.py) · [CRT counts](dyadic_norm_crt_through_1249.json) · [PARI program](auditoria_normas_diadicas.gp)

The independent implementation writes \(d=\gcd(u,z)\), \(M=N/d^2\), \(u'=u/d,\ z'=z/d\). Then \(z'\) is invertible modulo \(M\), since \(u',z'\) are coprime. The two roots of 2 at each odd prime power of \(M\) are known explicitly from \(v\) above. The Chinese remainder theorem gives their combinations \(r\bmod M\). For one choice of sign, \(u'=|rz'-Ma|\). The inequality \(3z'<u'\) gives \(2u'z'<M\), so \(|r/M-a/z'|<1/(2z'^2)\). By Legendre's criterion the reduced fraction \(a/z'\) occurs as a convergent. The case \(M=1\) has no such point with \(z'>0\). Enumerating these convergents and applying the exact norm test recovers the cone independently of Euclidean factorization in the ring.

## Search using the ratio of the coordinates

All eligible pairs have \(1/k<z/u<2/k\). Indeed \(s<B/60\) implies, from the same identity and \(Z>L-0.52\), that \(s<B/(1.9L)\) for \(B>B_0\). Hence \(1/(2L)<z/u<30/(29\cdot1.9L)\). Also \(\sqrt N/2<B<\sqrt N\) from the cone, giving \(0.33k<L<0.36k\) for \(k\ge92\).

To test exponent ranges with many classes, split the list of prime-power choices into two groups. Sort the reduced representatives of one group by their exact rational slopes. When \((u_1,z_1)\) in the other group multiplies a representative of slope \(\beta\), the resulting slope is
\[
\frac{z_1+u_1\beta}{u_1+2z_1\beta}.
\]
It is strictly increasing on the search interval. Inverting at \(1/k\) and \(2/k\) determines the exact range of entries to visit by two binary searches. Both reduced factors have real embedding divided by the square root of their norm in \(((1+\sqrt2)^{-1},1+\sqrt2)\). Thus at most one multiplication by \(3+2\sqrt2\) or its inverse is needed to reduce the product. The code tests the three possibilities. [Exact sorted-slope search](filter_dyadic_norm_angles.py)

For the 336 input exponents the product ranges contain **76,368,252** classes. The algorithm selected **49,160** representatives in the necessary angular interval and tested the prime-sum inequalities on them. No candidate survived. The table supports selected exponents through \(1597\); the missing rows interrupt the continuous exclusion. [Per-exponent results](dyadic_norm_angular_records.json)

## Prime factors and reproduction

Each factor list was multiplied out and every distinct factor was proved prime with PARI/GP's \(\texttt{isprime}\). The factor input contains the complete rows used, including supplemental factorizations queried from FactorDB. At the time of the check the Cunningham table and the FactorDB snapshot both had an unresolved composite part at \(k=1256\); no claim about exponent \(e=1253\) relies on its factorization. [Exact factor input](dyadic_prime_interval_factors.json) · [Cunningham project, November 2026 main table](https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt) · [FactorDB entry for the first missing exponent](https://factordb.com/index.php?query=2%5E1256%2B1)

Run with Python 3.9 or later, with assertions enabled, and supply the local PARI executable to the first command.

~~~sh
python verify_dyadic_factors.py dyadic_prime_interval_factors.json --gp gp
python enumerate_dyadic_interval_norms.py dyadic_prime_interval_factors.json --last 1249 --output dyadic_norm_classes_through_1249.json
python filter_dyadic_norm_angles.py dyadic_prime_interval_factors.json --last 1597 --output dyadic_norm_angular_records.json
python auditar_normas_diadicas_crt.py dyadic_prime_interval_factors.json --last 1249 --output dyadic_norm_crt_through_1249.json --compare-cone dyadic_norm_classes_through_1249.json --compare-angular dyadic_norm_angular_records.json
~~~

The smaller third check can be reproduced by writing the output of \(\texttt{gp -q -f auditoria_normas_diadicas.gp}\) to \(\texttt{auditoria_normas_diadicas_pari.txt}\), then running \(\texttt{python auditoria_normas_diadicas.py}\) in the same directory. [PARI postprocessing and exact bounds](auditoria_normas_diadicas.py)
