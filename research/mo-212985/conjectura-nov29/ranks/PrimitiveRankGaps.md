# Widely separated cutoffs when a primitive numerator is fixed

For a genuine triple put \(d=2t+1-2j\) and \(g=\gcd(i,j,d)\), where \(i,j\) are the prime and nonprime ranks. Write \((m,n,k)=(i/g,j/g,d/g)\). At a possible second triple, \(k\) is a positive odd integer. For each **fixed** \(k\), the number of such triples up to last nonprime cutoff \(X\) is
\[
                        O_k(1+\log\log X)\qquad (X\ge3).
\]
More precisely, for distinct triples in this family with sufficiently large cutoffs \(B<B'\),
\[
       \frac{\log B'}{\log B}\ \ge\ e^{2/k^2}-o_k(1)
       \quad\text{as }B\to\infty .
\]
The gcd uses all three ranks as specified above. In particular this result need not apply when only the numerator of \(d/i\) in lowest terms is fixed.

## The integer controlling the spacing

Write \(L=\log B\), \(R=(m/k)^2\) and \(K=nk-m^2\). From the rank product and projected-rank estimates,
\[
 \frac{jd}{i^2}=1+\frac{\tfrac12\log L-\tfrac14}{L}
      +O\!\left(\frac{\log L}{L^2}\right),\qquad
 (d/i)^2=L^{-1}+O((\log L)/L^2).
\]
For the second estimate, in the notation of the product calculation \(d/i=2u(x/i)\), where \(u=1/(2L)+O(1/L^2)\) and \(x^2/i^2=L+O(\log L)\). These expansions also follow from the usual prime number theorem with remainder; no assumption on the zeta zeros beyond those classical estimates is needed. Inverting gives \(R=L+O(\log L)\) and \(L=R+O(\log R)\). Since \(K=m^2(jd/i^2-1)\), substitution gives
\[
   K=k^2\log(m/k)-k^2/4+
      O\!\left(\frac{k^4\log^2(m/k)}{m^2}\right) .                 \tag{1}
\]
All implicit constants in this identity can be chosen absolute for sufficiently large \(m/k\). The integer also satisfies \(K\equiv-m^2\pmod k\). [Expansion of the three-rank product](ThreeRankProduct.md) · [Monotonicity of the projected rank](ThreeRankDirections.md)

For fixed \(k\), the main terms on the right of (1) at successive integers \(m\) differ by \(k^2\log(1+1/m)\asymp_k 1/m\). The error there and at any later integer is \(O_k((\log m)^2/m^2)=o_k(1/m)\). It follows that among admissible sufficiently large integers \(m\), the associated integral values \(K\) increase strictly. A single value of \(m\) allows at most one triple: it prescribes \(H_2=k/m\), a strictly decreasing function of the real mass. Also \(m/k\asymp\sqrt{\log B}\). Up to \(B\le X\) the increasing integers \(K\) therefore have size \(O_k(1+\log\log X)\). Smaller \(m\) or cutoffs contribute only a constant depending on \(k\), using the finite coverage and the same monotonicity.

Finally, if two such triples have \(B<B'\), then \(m<m'\), and (1) gives \(1\le K'-K=k^2\log(m'/m)+o_k(1)\). Combining this with \(\log B=(m/k)^2(1+o_k(1))\) gives the claimed spacing. For \(k=1\) the limiting lower factor on the logarithmic cutoff scale is \(e^2\). Two widely separated triples, or a single further triple, remain compatible with the estimate.
