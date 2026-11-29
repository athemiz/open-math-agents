# When one product of discriminants certifies the target

Let \(Y=T(t)=T(B)-P(B)>0\) be an actual triangular nonprime prefix, \(U=P(B)>0\), \(h=B-t\), \(J=B+t+1\), and \(H(S)=(8S+1)(8(S+U)+1)\). The target itself makes \(H(Y)\) a square. The criterion below shows when an integer \(S\) near \(Y\) with a square product must actually equal \(Y\). It applies before knowing whether an upper prime prefix hits the target.

**If \(U\) is semiprime and \(B>36.2\) trillion, the only integer \(S\in[Y/4,4Y]\) with \(H(S)\) square is \(S=Y\).** A more general factor condition below gives an isolating interval containing the full upper prime crossing even with additional factors in \(U\). [Three neighboring prefixes](README.md) · [Earlier semiprime triangular-index classification](../modulo-primo-real/GenuineSemiprime.md)

## All possible masses for one fixed lower sum

Let \(U_o\) be the odd part of \(U\). The complete list of nonnegative \(S\) with \(H(S)\) square is

\[
 S=\frac{k+(2U)^2/k-4U-1}{8},\qquad k\mid U_o^2,\quad k\equiv1\pmod8.
\]

Indeed the positive integers \(A,D=(8S+4U+1\mp\sqrt{H(S)})/2\) have opposite parity, sum \(8S+4U+1\) and product \((2U)^2\). Their odd member \(k\) divides \(U_o^2\), and the even member absorbs the full power of two. If \(U\) is odd the even member is 4 modulo 8, and if \(U\) is even it is zero modulo 8. Thus \(k\equiv1\pmod8\) in either case. The converse follows by taking the difference of these two divisors for the square root. The sum of the two distinct positive factors exceeds \(4U\) by the arithmetic-geometric mean inequality, giving \(S\ge0\). Distinct odd divisors give distinct unordered pairs and hence distinct masses. In particular the number of candidates is exactly the number of divisors of \(U_o^2\) in that residue class. Computing the two closest other entries about \(Y\) gives its exact isolating interval without knowing any upper prime sums.

For each of the 20 archived lower hits with \(U>0\), the only such integer throughout the *closed* interval from the prime prefix immediately preceding the first crossing to the one immediately following it is \(Y\). At \(B=34\), for example, \(U=160\); the entire infinite half-line contains just two allowed masses, 435 and 12,720, whereas the actual crossing is 440. At \(B=1\), \(U=0\) makes every product square and the first prime prefix is 2. The verifier compares 167,155 bounded cases directly against integer square roots and checks another 5,568 seeded boundary controls. [Exact isolating intervals and prefix brackets](product_catalog.json) · [Verifier](check_product_catalog.py) · [Integer identity in Lean](ThreeProducts.lean)

## A uniform interval for every lower hit

For every genuine lower hit above 36.2 trillion, put \(w=\log B\). No other integer within \((3/2)w^2\) of \(Y\) has square product, with no factorization hypothesis. There is a larger one-sided exclusion in three of the four parity cases. In the table \(\Delta\) is the minimum distance from \(h^2\) to a strictly smaller integer in one of the admissible residue classes of the smaller divisor. A positive overshoot giving a square product must exceed \((3/2)\Delta w^2\).

| Endpoint factors | Admissible divisor residues modulo 8 | \(\Delta\) |
|---|---|---:|
| \(h\) odd and \(4\mid J\) | 0, 1 | 1 |
| \(h\) odd and \(J\equiv2\pmod4\) | 1, 4 | 5 |
| \(h\equiv2\pmod4\) | 1, 4 | 3 |
| \(4\mid h\) | 0, 1 | 7 |

In fact the positive smaller factor is \(A=h^2-E(S-Y)\), using the strictly increasing function \(E\) defined in the [three-prefix calculation](README.md). Its derivative is below \(.6/w^2\) for \(|S-Y|\le B^2/1000\), as shown below. A square product forces \(A\) integral. If \(0< S-Y\le(3/2)\Delta w^2\), the decrease in \(A\) is positive and less than \(.9\Delta\), impossible by the table. For negative displacements the two-sided result uses the minimum integer spacing of one. The prime number theorem gives \(h\sim B/(2w)\), so \(E'(z)\sim1/(2w^2)\) uniformly on \(|z|=O(w^2)\); the asymptotic lower bound for a positive square-product overshoot is \((2-o(1))\Delta w^2\).

## Semiprime lower mass

Write \(w=\log B>31.2\). We have \(2U=hJ\), \(B/(2w)<h<.52 B/w\) and \(1.98B<J<2.01B\). The lower bound on \(h\) follows from \(P(B)>B^2/(2w)\) and \(J\le2B\). As \(h,J\) have opposite parity and are both greater than four, the odd one is prime and the even one is twice a prime if \(U\) is semiprime. The two primes are odd and distinct because \(J/h>3\). With \(a<b\) these primes, we have \((h,J)=(a,2b)\) or \((2a,b)\). Consequently \(b>10a\) and \(a^2>100b\): indeed \(a>B/(4w)\), \(b<2.01B\), and \(B>3216w^2\) for \(w>31.2\). [Bounds and references](README.md) · [Semiprime factorization at a genuine cutoff](../resto-minimo/LeastTriangle.md)

For smaller cutoffs the continuous catalog contains no semiprime \(U\) at all. This is checked by counting the prime factors of \(hJ=2U\) with multiplicity in every positive-\(U\) record. The semiprime conclusion consequently holds at every height. [Catalog factor audit](product_catalog.json)

The odd divisors in the formula are \(a^i b^j\) for \(0\le i,j\le2\), subject to the residue condition. The choices \((0,2),(2,0)\) produce

\[
 Y_1=((b-2a)^2-1)/8,\qquad Y_2=((2b-a)^2-1)/8.
\]

One equals \(Y\), and \(Y_2>4Y_1\). Also \(b^2/16<Y_1<Y_2<b^2/2\). The candidate for \((1,1)\), when integral, is \((ab-1)/8<Y_1/4\). For each of the other six choices, at least one member of the factor pair \(a^i b^j,4a^{2-i}b^{2-j}\) is at least \(a^2b>100b^2\). Then \(8S\ge a^2b-4ab-1>16b^2\), giving \(S>4Y_2\). These comparisons prove the assertion throughout the closed interval.

## Larger families of lower factorizations

Suppose at the same heights that \(h=m a\), \(J=n b\) with \(a,b\) primes and positive integer cofactors. It suffices that

\[
 b^2>2h^2,\qquad (mn)^2 b<h^2/2.
\]

Then \(Y\) is the only product-square mass in the closed window \(|S-Y|\le(3/2)w^2 a\). This includes the first prime prefix reaching \(Y\) whenever \(m\le\sqrt w/3\) and \(n\le w\), so the single square test at that genuine crossing is equivalent to exact equality.

To see this, with \(z=S-Y\) use the function \(E(z)\) in the three-prefix proof. Its bound \(0<E'(z)<.6/w^2\) holds even for \(|z|\le B^2/1000\): both square roots exceed \(1.95B\), since \(y>1.96B\) and \((1.96)^2-.008>(1.95)^2\). The entire proposed window lies in this region because \(a\le h<.52B/w\). At a square product the smaller factor \(A=h^2-E(z)\) is an integer divisor of \(h^2J^2\) and satisfies \(|A-h^2|<.9a\). In particular \(h^2/2<A<2h^2\). If \(a\nmid A\), then \(A\mid(mnb)^2\). Since \(A<b^2\), its exponent at the prime \(b\) is at most one. Hence \(A\le(mn)^2 b<h^2/2\), a contradiction. Thus \(a\mid A\). As \(a\mid h^2\), the small distance forces \(A=h^2\), and strict monotonicity gives \(z=0\).

For the stated cofactor bounds, \(b=J/n>1.98B/w\), whereas \(h<.52B/w\), so \(b^2>2h^2\). Also \((mn)^2 b<(w^3/9)2.01B<B^2/(8w^2)<h^2/2\), using \(B>2w^5\) for \(w>31.2\). The window radius exceeds \(2B\sqrt w\). At \(N=\lfloor2B\sqrt w\rfloor\), Axler gives \(P(N)>N^2/(2\log N)>T(B)>Y\), since \(N>1.9B\sqrt w\) and \(\log N<1.1w\). Thus the first crossing prime is at most \(N\) and its overshoot is less than that prime. This establishes the assertion at the actual crossing. The same comparison puts the first crossing in \([Y/4,4Y]\) in the semiprime case, since \(Y>.47B^2\). [Prime-sum estimates](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf#page=3)
