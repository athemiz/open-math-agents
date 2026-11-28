# Powers of two in the sum of the primes between the endpoints

Write \(T(t)=t(t+1)/2\), let \(P(b)\) sum the primes through \(b\), and put \(C(b)=T(b)-P(b)\). At a coincidence \(Y=P(p)=T(t)=C(b)\) with prime \(p\), the bound and finite check below give \(b<p\). The actual interval sum is

\[
S=\sum_{b<q\le p,\ q\text{ prime}}q=Y-P(b)=2T(t)-T(b).
\]

**If \(S=2^e\) at a genuine coincidence, then \(e\ge9\) and \(e\equiv1\pmod4\). Moreover \(3\nmid P(b)\) and \(P(b)\equiv3\) or \(4\pmod5\).** The underlying algebraic classification is exact. There are integers \(0<t<b\) with \(b\) composite and \(2T(t)-T(b)=2^e\) if and only if \(e=0,7\) or \(e\equiv1\pmod4\). These algebraic witnesses specify the triangular indices and the required values of the sums.

## Classification of the norm

Put \(k=e+3\), \(x=2t+1\), and \(y=2b+1\). Then

\[
N=2^k+1=8S+1=2x^2-y^2.
\]

For a prime \(\ell\equiv3,5\pmod8\), the supplementary law for 2 shows that \(\ell\mid N\) forces \(\ell\mid x,y\). Dividing the two coordinates by \(\ell\) and repeating shows that \(v_\ell(N)\) is even. Consequently every positive odd divisor \(D\) with \(\gcd(D,N/D)=1\) is \(1\) or \(7\pmod8\). Indeed, every prime factor of \(D\) in the two inert classes then has its full, even exponent, while the remaining prime factors are \(1\) or \(7\pmod8\).

For odd \(k\), if \(3\nmid k\), expansion of \((-1+3)^k+1\) gives \(2^k+1\equiv3k\pmod9\), an inert prime of valuation one. If \(3\mid k\) and \(k>3\), write \(s=2^{k/3}\) and \(F=s^2-s+1\). Then \(N=(s+1)F\), \(s\equiv-1\pmod3\), \(F\equiv3\pmod9\), and \(\gcd(F,s+1)\mid3\). The last two facts follow by writing \(F=(s+1)^2-3(s+1)+3\). Thus \(D=F/3\) is coprime to \(N/D=3(s+1)\). As \(s\equiv0\pmod8\), we have \(D\equiv3\pmod8\), a contradiction. The exceptional odd exponent is \(k=3\).

For \(k=2m\) with \(m\) odd, \(N=4^m+1\equiv5m\pmod{25}\), by expansion of \((-1+5)^m+1\). Thus \(5\mid m\) is necessary. If \(m=5n>5\), write \(s=4^n\) and \(F=s^4-s^3+s^2-s+1\). Then \(N=(s+1)F\), \(s\equiv-1\pmod5\), \(F\equiv5\pmod{25}\), and \(\gcd(F,s+1)\mid5\). For the last two facts set \(v=s+1\) and use \(F=5-10v+10v^2-5v^3+v^4\). Thus \(D=F/5\) is coprime to \(N/D=5(s+1)\), and \(D\equiv5\pmod8\) because \(8\mid s\). This is again impossible. The exceptional exponent in this branch is \(k=10\).

For \(k=4d\), put \(r=2^d\) and \(A=r^2+1\). The centers \(x=A+r\), \(y=A+2r\) are positive odd integers with \(x<y\). They satisfy

\[
2x^2-y^2=A^2-2r^2=r^4+1=2^{4d}+1.
\]

They give the composite even cutoff \(b=r^2/2+r\). For \(k=3\) use \((x,y)=(15,21)\), giving \((t,b)=(7,10)\) and \(S=1\). For \(k=10\) use \((x,y)=(45,55)\), giving \((t,b)=(22,27)\) and \(S=128\). The infinite family \(k=4d\) has \(T(b)-T(t)\sim b^{3/2}/\sqrt2\), whereas the genuine lower prime sum is asymptotic to \(b^2/(2\log b)\). Thus the norm condition leaves an infinite family of algebraic survivors even when the lower index must be composite.

## The genuine small cases and two more residues

For \(b\ge26\), \(T(b)-2P(b)>128\). Check the six initial values at \(b=26,\ldots,31\), which are \(151,178,206,177,207,176\). Every later step of six increases the difference by at least \(2b-8\), since at most two of the six integers are prime. Subtracting their total twice from the sum of all six gives the stated bound. Thus \(P(p)=C(b)>P(b)\) implies \(p>b\) in this range. For \(b\le25\), \(C(b)\le225<P(41)=238\). Direct enumeration through these bounds gives only \((b,t,p,S)=(9,7,11,11)\). The necessary norm exponents at genuine dyadic hits therefore satisfy \(e\ge9\), \(e\equiv1\pmod4\).

In that class, \(S\equiv2\pmod3\) and \(S\equiv2\pmod5\). The residues of triangular numbers modulo 3 are 0 and 1. Since \(S=2T(t)-T(b)\), the two triangular residues must differ, giving \(3\nmid U=P(b)=T(b)-T(t)\). Modulo 5, \(2x^2-y^2\equiv2\) allows only \((x^2,y^2)\equiv(1,0),(4,1)\). Hence \(8U=y^2-x^2\equiv4,2\pmod5\), or \(U\equiv3,4\pmod5\).

## A more general cyclotomic test

Let \(8S=A^j\) with \(8\mid A\), \(j\) odd, and let \(\ell\equiv3,5\pmod8\) be prime with \(\ell\mid A+1\). At a coincidence one must have \(\ell\nmid j\) and \(v_\ell(A+1)\) even. If \(\ell\mid j\), set \(s=A^{j/\ell}\) and \(F=(s^\ell+1)/(s+1)\). Since \(\ell\mid s+1\), expansion at \(-1\) gives \(F\equiv\ell\pmod{\ell^2}\) and \(\gcd(F,s+1)\mid\ell\). Therefore \(F/\ell\) is a coprime divisor of \(N\) congruent to \(\ell\pmod8\), which the norm forbids. When \(\ell\nmid j\), the alternating quotient \((A^j+1)/(A+1)\) is \(j\pmod\ell\), so the valuation is that of \(A+1\).

### Cubes with arbitrary bases

If \(S=r^3\), then necessarily

\[
r\bmod12\in\{0,1,3,8,10,11\},\qquad
 r\equiv1\pmod3\ \Longrightarrow\ v_3(2r+1)\text{ is odd}.
\]

Indeed, put \(a=2r+1\) and \(F=4r^2-2r+1\). Then \(N=aF\), \(\gcd(a,F)=\gcd(a,3)\), and \(F\equiv a\pmod8\) since \(F-a=4r(r-1)\). If \(3\nmid a\), the divisor \(a\) is coprime to its complement, so \(a\equiv1,7\pmod8\). This gives \(r\equiv0,3\pmod4\) combined with \(r\not\equiv1\pmod3\). When \(3\mid a\), we have \(F\equiv3\pmod9\), so \(F/3\) is coprime to \(3a\) and is congruent to \(3a\pmod8\). Its class must be \(1\) or \(7\pmod8\), giving \(r\equiv1,2\pmod4\) combined with \(r\equiv1\pmod3\). In that case \(v_3(N)=1+v_3(a)\) is even.

The algebraic controls \(r=1,3,8\) have centers \((15,21),(17,19),(73,81)\), respectively, all with composite lower cutoff. The base \(r=2\) is ruled out by \(N=65\), and \(r=4\) has \(v_3(2r+1)=2\) and \(N=3^3\cdot19\). The base \(r=15\) satisfies the displayed test but \(N=27001=13\cdot31\cdot67\) has a simple inert factor 13.

## The interval primorial and the earlier restrictions

For \(M=\prod_{b<q\le p}q\) over primes and \(R=\sum_{b<q\le p}1/q\), the reduced denominator of \(R\) is exactly \(M\). The numerator \(\sum_q M/q\) is a unit at every participating prime. At a hit \(\gcd(M,Y)=1\), since \(Y=T(t)\) and \(t+1\le b\). The only possible common prime of \(M\) and \(U\) is \(b+t+1\), from \(2U=(b-t)(b+t+1)\). There can be at most one common prime of \(M\) and \(S\), since \(0<S<T(b)<b^2\). Exactly this common factor, if present, cancels in \(SR\). Cancellation cannot be forced just by requiring a triangular prime prefix close to the lower one. At the genuine upper prime \(1327\), \(P(1327)=T(516)=133386\), its canonical cutoff is \(564\), and \(S=107586=2\cdot3^2\cdot43\cdot139\). The 114 primes in the interval are all greater than 564, so multiplication by \(S\) leaves the full denominator of \(R\). At the exact hit 28, the interval contains only 11, which cancels completely.

Section 185 concerns divisors near \(b\) and the denominators associated with \(2p+1\). Sections 186–189 concern square classes or curves tied to the terminal prime, including adjacent genuine prefixes. Sections 190–196 use divisor filters, consecutive sums, crossing denominators, and translations. Section 197 supplies the norm identity used here. The new conclusion uses specific cyclotomic divisors of the interval sum after the shift \(8S+1\). It restricts the exponents of genuine interval powers and gives an exact description of what the norm alone allows in the dyadic case.

The portable script `auditar_potencias_da_soma_do_intervalo.py --max-exponent 4096` checks both kinds of rejection certificates, the algebraic witnesses, the exact small hit, and the uncancelled interval primorial in the real example. It uses only Python's standard library. The Lean source `PotenciasNoIntervaloPrimo.lean` checks the norm exponent classification, its application to the official prefix sums, and the witnesses for each algebraically permitted exponent. The companion `ExpoenteDiadicoOficial.lean` proves `official_dyadic_prime_interval_large`, the genuine restriction \(e\ge9\) and \(e\equiv1\pmod4\), using the certified small-endpoint theorem and a six-step prime-sum bound beginning at 60. Compile the two modules in that order with the existing module `NormasDoIntervaloPrimo` available. Compile [VerifiedRange.lean](VerifiedRange.lean) under the local module name `BaseDaProva` on that same search path. Both proofs report only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.
