# Two square classes at the last prime

Suppose \(T(t)=C(b)=P(p)\) at a second solution. The earlier coverage and explicit prime-sum bounds give \(p>5b\), \(b>36\cdot10^{12}\) and \(b>t\). Set \(L=p+1\), \(n=L/2\). For \(i=t,b\), choose \(\alpha_i=i+1\) if \(i\) is even and \(\alpha_i=-i\) if \(i\) is odd. Set \(m_i=L-\alpha_i\). These are the signed half-sum at the initial root and the positive absolute half-sum at the terminal root. Both are odd. In particular \(\alpha_i(\alpha_i-1)=2T(i)\).

**If \(p+1\) is a power of two or \((p+1)/2\) is prime, the positive integers \(\lvert\alpha_t\rvert m_t\) and \(\lvert\alpha_b\rvert m_b\) have different squarefree parts.** Some odd prime occurs to different valuation parities in these two products. The conclusion is a necessary restriction on a hypothetical second solution at these endpoints.

Indeed \(\alpha_i m_i\equiv L-1\bmod4\), as \(\alpha_i\) is odd and \(L\) is even. If the signs of the two \(\alpha_i\) differ, the absolute products have opposite residues modulo 4 and cannot have equal square classes.

Suppose next that the signs agree and the square classes coincide. Put

\[
 X=|\alpha_t|m_b,\quad Z=|\alpha_b|m_t,\quad g=\gcd(X,Z).
\]

The product \(XZ=(|\alpha_t|m_t)(|\alpha_b|m_b)\) is a square. Thus \(X=gu^2,\ Z=gv^2\) for positive coprime odd integers \(u,v\). The common sign makes the cross terms cancel, giving \(\lvert X-Z\rvert=Lh\) with \(h=b-t>0\). As \(t,b\) have the same parity, \(h\) is even. The positive integers

\[
 A=|u-v|/2,\qquad B=(u+v)/2
\]

are coprime. A common divisor would divide \(B+A\) and \(B-A\), which are \(u,v\) in some order. Their product satisfies \(gAB=n(h/2)\). Also \(B^2\le (b+1)(p+b+2)/g\) and \(2B<L\). For the strict inequality it suffices that \(4(b+1)(p+b+2)<(p+1)^2\). It holds for \(p\ge5b+1,\ b\ge17\), since the difference equals \(b(b-17)+(b-8)+(p-5b-1)(p+b-1)\).

Let \(d=\gcd(n,g)\) and \(N=n/d\). Then \(N\mid AB\). Coprimality separates the prime powers of \(N\) between \(A\) and \(B\). In particular \(N\) has a divisor \(j\) with

\[
\gcd(j,N/j)=1,\qquad  N/B\le j\le A .
\]

If \(L\) is a power of two then \(g\) is odd and \(N=n\) is a power of two. Hence \(n\) divides \(A\) or \(B\), whereas \(A<B<n\). If \(n\) is an odd prime then \(|\alpha_i|\le b+1<n\), and \(m_i\equiv-\alpha_i\bmod n\). Thus \(n\nmid g\) and the same contradiction applies.

More generally, if \(n\) is a prime power and the classes coincide then \(N\le B\) (also when \(N=1\)). From \(g\ge d\) and the upper bound on \(B^2\) one gets

\[
 d\ \ge\ \frac{(p+1)^2}{4(b+1)(p+b+2)} .
\]

Since \(b\sim p/\sqrt{\log p}\) along any unbounded sequence of solutions, this forces at least \((1/4+o(1))\sqrt{\log p}\) in the common factor \(d\). The prime-power restrictions use the actual separation between the upper and lower endpoints. They add conditions when a system of local square classes still allows the two indicated products to have equal squarefree parts.

## When the two square classes are independent

If \(L\) is a power of two, each of the two positive classes is also nontrivial. In fact \(a=|\alpha_i|\) and \(m_i\) are coprime odd integers. If their product were square, they would both be odd squares. For positive \(\alpha_i\), their sum \(L\) would be 2 modulo eight, impossible here. For negative \(\alpha_i\), write \(a=u^2,\ m_i=v^2\). Then \((v-u)(v+u)=L\). The two even factors have gcd two, so \(v-u=2,\ v+u=L/2\). This gives \(a=(L/4-1)^2>b+1\), contradicting \(a\le b+1\).

The same independence holds if \(L=2\ell\) with \(\ell\equiv3\bmod4\) prime. Again \(a,m_i\) are coprime. The sum of two odd squares is 2 modulo eight and their difference is 0 modulo eight. Neither can equal \(L\equiv6\bmod8\). In both families, adjoining the square roots of the two products would therefore give an extension of degree four over the rationals. The [Lean theorem for the two prime-endpoint shapes](ClassesDosCentrosAssinados.lean) proves the distinction between the two positive classes under the explicit hypotheses \(p>5b,\ b\ge17\). A [separate calculation](OddPartsAtTheLastPrime.md) combines both prime sums with the spacing of exponents in \(p+1\).
