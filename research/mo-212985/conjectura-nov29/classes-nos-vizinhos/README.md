# Three neighboring prime prefixes at a triangular coincidence

Write \(T(n)=n(n+1)/2\), \(P(a)=\sum_{p\le a}p\), and let \(Y=T(t)=T(B)-P(B)\) be a triangular prefix of the positive nonprimes. Set \(U=P(B)\). For an actual prime prefix of mass \(S\), form the integer

\[
H(S)=(8S+1)(8(S+U)+1).
\]

Its being a square means the two factors have the same squarefree part. At a triple \(S=Y\) both factors are squares. Keep the same lower mass \(U\) and choose *any* three consecutive upper prime prefixes containing the triple. Write their masses as \(P(p)-p,P(p),P(p)+q\), where \(q\) is the successor of \(p\), and put \(g=q-p\).

**If \(g\le1600\), at least one of the three products \(H\) is a nonsquare.** This holds in each of the three possible positions of the triple and without a height cutoff. For example, when the triple is in the middle, the assertion concerns its actual predecessor and successor. It imposes no bound on the squarefree parts themselves. A second triple can still have a nonsquare at a neighboring rank. [Original question](https://mathoverflow.net/questions/212985) · [Earlier norm tests on the preceding prime](../../NormsAtThePreviousPrimeSum.md)

There is a counting statement without a fixed bound of 1600. Above the previously verified range, if all three products are squares and \(g\le(5/3)(\log B)^2\), there are at most a constant number of possible triples per dyadic band of middle primes. A square gap \(g\) in this range is impossible. The bounds here are conditional on the observed square products, not estimates for the frequency of all triples.

A separate single-prefix criterion fully characterizes the integer masses producing a square for a fixed \(U\). With semiprime \(U\) the genuine lower target is alone throughout \([Y/4,4Y]\) at large cutoffs. The exact divisor enumeration also isolates every archived nonzero-denominator lower target across the observed neighboring prime sums. [Single-prefix theorem and catalog](IsolatingTheTarget.md)

## Turning the prime steps into a norm equation

Let \(B>B_*=36\,200\,000\,000\,000\), \(w=\log B\), \(x=2B+1\), \(y=2t+1\), \(h=B-t\), \(J=B+t+1\). Then \(x^2-y^2=8U\). Define at displacement \(z\) from the true mass

\[
 R(z)=\sqrt{(x^2+8z)(y^2+8z)},\qquad
 E(z)=(R(z)-xy-8z)/2.
\]

At a square product \(R\) is odd and \(E\) is integral. The two positive factors

\[
 A(z)=h^2-E(z),\qquad D(z)=J^2+8z+E(z)
\]

have constant product \(h^2J^2\) and difference \(R(z)\). Direct differentiation gives

\[
 E'(z)=2(\sqrt{x^2+8z}-\sqrt{y^2+8z})^2/R(z)>0,
 \qquad E''(z)=-8(x^2-y^2)^2/R(z)^3<0.
\]

Let \(m=P(p)-Y\), so \(m\in\{p,0,-q\}\). Throughout the three steps the explicit bounds below give \(0<E'<0.6/w^2\) and \(|E''|<2.5/(w^2B^2)\). Decompose the second difference into the symmetric second difference at offsets \(\pm p\) and a final interval of length \(g\). Since \(p<1.05B\sqrt w\),

\[
-3/w<E(m+q)-2E(m)+E(m-p)<3g/(5w^2).
\]

If all three products are squares and \(g\le5w^2/3\), this integer is zero. Let \(e=E(m)-E(m-p)=E(m+q)-E(m)\); then \(0<e<0.6p/w^2<p\). Write \(A(m)=rL\), \(e=sL\) with positive coprime \(r,s\) and write \(D=D(m)\). We have \(r>s\) by positivity at the right endpoint. The constant product gives

\[
 (r+s)(D-8p-e)=rD,\qquad (r-s)(D+8q+e)=rD.
\]

Thus \(r+s\mid D\) and \(r-s\mid D\). In particular \(8p=s(D/(r+s)-L)\), \(8q=s(D/(r-s)-L)\). As \(p,q\) are distinct primes, \(s\mid8\). Elimination gives the exact relations

\[
s^2D=4g(r^2-s^2),\qquad p=\frac{g(r-s)}{2s}-\frac e8,
\qquad g R(m)=16pq+(p+q)e.
\]

For the last identity one may use \(R(m)=D-rL\) and the first two. Let the true position be \(i=-1,0,1\) (left, middle, right). Then \(h^2=(r-is)L\). In the middle \(J^2=D\); on the two sides \(J^2=rD/(r-is)\), since \(D\) is the larger factor. Put \(d=\operatorname{sf}(g)\). We obtain a positive integral solution

\[
 K^2-d b^2=s^2.
\]

For \(i=0\), \(K=r\) and \(sJ=2\sqrt{gd}\,b\). For \(i=\pm1\), \(K=2r+is\) and \(sJ=\sqrt{gd}\,b\). Indeed \(s^2J^2\) is \(4g(r^2-s^2)\) or \(4gr(r+is)\), respectively; the integer \(K^2-s^2\) has squarefree part \(d\). In the outside cases \(K,s\) need not be coprime. [Algebra checked in Lean](ThreeProducts.lean)

## Explicit ranges and the number of possible centers

At a possible second triple, the old genuine lower coverage and Axler estimates give \(w>31.2\), \(w-.52<T(B)/U<w-.50\) and \(5B<p_*<1.05B\sqrt w\) for the prime \(p_*\) at the triple. These bounds hold on this range by the same prime-sum comparisons; the earlier general coverage in fact places a second triple above 46 trillion. Since \((y/x)^2>29/30\), we have \(t>.98B\), \(J>1.98B\), \(h=B(B+1)/(J(T(B)/U))<.52B/w\) and \(8U<4.1B^2/w\). [Prime endpoint bounds](../../ProdutosCruzadosDoSalto.md) · [Axler, Theorems 1.1 and 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf#page=3)

Bertrand's postulate gives \(2.5B<p<2.1B\sqrt w\), \(q<2p\). With \(v=\log p\), this initially gives \(v<1.08w\) since \((\log(2.1)+\tfrac12\log w)/w\) decreases for \(w>31\). Write \(z_p=T(p)/P(p)\), so \(v-.52<z_p<v-.50\). Since \(|P(p)-T(t)|\le2p\),

\[
 p^2<2P(p)v<(B(B+1)+4p)v<(1.05)^2 B^2w.
\]

Also \(P(p)>.479B^2\) and hence \(p^2=2P(p)z_p p/(p+1)>25 B^2\). For \(|z|\le3p\) each square root in \(R(z)\) exceeds \(1.95B\). Rationalizing their difference gives an upper bound \(4.1B/(3.9w)\). These constants imply the asserted derivative bounds on every interval used above.

If the integer second difference vanishes, then

\[
4v-5<g<4v,\qquad \frac{2s}{g}e^{g/4}<r<\frac{3s}{g}e^{(g+5)/4}.
\]

For detail, \(16p^2/R(m)\) differs from \(4z_p(y/x)\) by less than \(0.01\): the ratio equals \((p/(p+1))(1-y^{-2})(P(p)/Y)(xy/R(m))\). Here \(|P(p)/Y-1|<5p/B^2\) and \(|R(m)-xy|<18p\) by the derivative bound. The combined relative error is below \(20p/B^2\), so its absolute contribution is less than \(100 w^{3/2}e^{-w}<0.01\) for \(w>31\). Also \(1-.52/w<y/x<1\). In the gap identity the corrections \(16pg/R(m)\) and \((p+q)e/R(m)\) are positive. The first is below 0.01 using \(g\le5w^2/3\), and the second is below \(.53/w\) by \(R(m)>(1.95B)^2\). This gives the stated bounds on \(g\). The bounds on \(r\) follow from \(r=s(p+q+e/4)/g\), \(g\le5w^2/3\), and \(e<.6p/w^2\).

In a dyadic band \(Z\le p<2Z\) only a bounded number of even \(g\) are possible. For each \(g,s,i\), the allowed \(K\)'s lie in an interval of bounded multiplicative width. If \(d=1\), then \((K-b)(K+b)=s^2\) gives \(K\le(s^2+1)/2\), impossible in the large range. For \(d>1\), partition solutions by \((K,b)\bmod s^2\). In each class the quotient of any two \(K+b\sqrt d\) is an integral element of \(\mathbb Z[\sqrt d]\) of norm one: multiply by the conjugate and use the two congruences to divide by \(s^2\). If greater than one, such an element is at least \(2+\sqrt3\), by its integral half-trace. Hence there are only a bounded number of solutions per class in the window. Each \(K\) gives just one \(J\), and at most one true lower hit can have this \(J=B+t+1\) because both \(B\) and the target increase along distinct genuine nonprime cutoffs. This proves the counting result for arbitrary heights.

## Exhausting gaps through 1600

The rounding argument always applies to \(g\le1600\) because \(w>31.2\). The finite verifier enlarges the window for \(r\) with \(.693<\log 2<.694\). To enumerate the norm solutions use consecutive convergents \(P/Q,P_0/Q_0\) of \(\sqrt d\), choosing a basis with \(Q\le b<Q_{\mathrm{next}}\). For \((K,b)=u(P,Q)+v_0(P_0,Q_0)\),

\[
 |v_0|=|KQ-bP|\le \frac{s^2Q}{K+\sqrt d\,b} + b\,|\sqrt d\,Q-P| < \frac{s^2}{2\sqrt d}+1.
\]

For each \(v_0\), put \(A=P^2-dQ^2\), \(M=PP_0-dQQ_0\). The norm equation then requires \((Au+Mv_0)^2=d v_0^2+A s^2\), by the unit determinant of the basis. Integer square roots give both signs, including nonprimitive solutions. [Search and endpoint tests](neighbor_pell.py)

For each resulting \(J>B_*\), start with \(1\le h\le J/10+1\) and \(B=(J+h-1)/2>B_*\). Iterate conservative interval bounds using \(h=2P(B)/J\), monotonicity of \(P\), and Axler at the two endpoints. The required middle prime is \(p=g(r-s)/(2s)-s h^2/(8(r-is))\) and the triangular target is \(T((J-h-1)/2)\). Compare its interval to Axler bounds for the actual mass \(P(p)-p,P(p),P(p)+p+g\), respectively. Independent extrema in expressions with repeated \(p\) only broaden the intervals. We need no primality assumption in these exclusion tests beyond the derivation of the candidate list.

The enlarged windows give 1,037 candidate tuples. Two have no lower cutoff above the frontier. For the other 1,035 the two possible mass intervals are disjoint. Below the frontier the only triple is 28 at prime 11. For the three placements at this triple the middle primes are 13, 11 and 7, respectively; each has a neighboring nonsquare product, as checked directly with \(U=17\). [Numerical certificate](certificate.json) · [Existing coverage](../../ContinuousCoverage36200.md)

```sh
python -B neighbor_pell.py --gap 1600 --out replay.json
```

An independent enumeration certified the maximal orders for all 488 real quadratic fields with PARI/GP, enumerated 10,992 norm-solution orbits and checked both ends of each exponent interval. It gives the same 1,037 tuples. A separate outward-rounded evaluation of the prime sums puts 425 model masses below the required interval and 610 above. The smallest separation exceeds \(1.64\cdot10^{25}\). At 28 the two adjacent actual prefix products used as nonsquare witnesses are \(137\cdot273=37401\) and \(329\cdot465=152985\), strictly between the squares of 193 and 194, and of 391 and 392, respectively. [Norm-orbit enumeration](audit_orbits.gp) · [Independent endpoint audit](audit_neighbor_pell.py) · [Audit result](audit_orbits_summary.json)
