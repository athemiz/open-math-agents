# Cofactors at the preceding prime prefix

Let \(T(x)=x(x+1)/2\), let \(P(x)\) be the sum of the primes at most \(x\), and let \(C(x)=T(x)-P(x)\). Suppose \(Y=T(t)=C(B)=P(p)\), with \(p\) prime and \(U=P(B)>0\). Write
\[
h=B-t,\qquad J=B+t+1,\qquad g=\gcd(h,J),\qquad W=P(p-1).
\]
For any prime \(\ell\), define the two cofactors
\[
K=\frac{U}{\ell^{v_\ell(U)}},\qquad R=\frac{U}{\gcd(U,W)}.
\]
Let \(R^\sharp\) be the least positive square divisible by \(R\), so \(R^\sharp=R\,\operatorname{sf}(R)\), where \(\operatorname{sf}(R)\) is the product of primes with odd valuation in \(R\). At any coincidence other than \(Y=28\), put \(w=\log B\). Then
\[
K^2R>\frac5{672}\frac{B}{w^{5/2}}>48\,000\,000,\qquad
K^2R^\sharp>17\frac5{672}\frac{B}{w^{5/2}}.
\]
The bounds can be multiplied by \(D=\gcd(P(B),P(p))\) and \(D^\sharp\), respectively, where \(D^\sharp\) is the least positive square divisible by \(D\).
In particular \(P(B)\) cannot be a prime power dividing \(P(p-1)\). More generally \(R=1\) requires \(K\ge28\,566\) for every choice of \(\ell\) and \(\gcd(P(B),T(B))=1\). If \(8p+1\) is squarefree then \(KR>B/(4w)>288\,000\,000\,000\).

## Exact divisibility

The lower equality gives \(2U=2(T(B)-T(t))=(B-t)(B+t+1)=hJ\) and \(J-h=2t+1\). The factors \(h,J\) have opposite parity, so \(g\) is odd and \(g^2\mid U\). The actual last prime contributes exactly \(p\) to the upper prefix. Consequently
\[
8W=(J-h)^2-(8p+1),\qquad
\gcd(g^2,W)=\gcd(g^2,8p+1).
\]
The second formula uses \(g^2\mid(J-h)^2\) and \(\gcd(g,8)=1\). Write \(F=8p+1\). Since \(g^2\mid U\),
\[
\frac{g^2}{\gcd(g^2,F)}\mid R,\qquad
\frac{g^2}{\gcd(g^2,R)}\mid F.
\tag{1}
\]
For the first divisibility, compare the exponents \(\max(0,v_q(g^2)-v_q(W))\) and \(\max(0,v_q(U)-v_q(W))\) at every prime \(q\). The second is the equivalent reverse comparison after solving for the minimum exponent required in \(F\). In particular \(g^2\le RF\).

Write \(h=A\ell^i,\ J=D_0\ell^j\), with \(\ell\nmid AD_0\). Then \(AD_0\le2K\), with equality for odd \(\ell\) and \(AD_0=K\) for \(\ell=2\). Since \(J>h>0\), both \(\ell^i=h/A\) and \(\ell^j=J/D_0\) are at least \(h/(2K)\). Thus
\[
g\ge\ell^{\min(i,j)}\ge\frac h{2K},\qquad
K^2R\ge \frac{h^2}{4F}.
\tag{2}
\]
If \(\ell\nmid F\), (1) in fact gives \(R\ge\ell^{2\min(i,j)}\), so \(K^2R\ge h^2/4\).

The integer \(Q=g^2/\gcd(g^2,R^\sharp)\) is a square and divides \(F\) by (1). For a prime \(p>3\), \(8p+1\) is not a square. Otherwise \(p=T(k)\), and a triangular prime can only be \(T(2)=3\). The quotient \(F/Q\) is therefore nonsquare and is \(1\bmod8\), because \(Q\) is an odd square. It is at least \(17\), so \(g^2\le R^\sharp F/17\), proving the second cofactor estimate after the same comparison as in (2). If \(F\) is squarefree, \(\gcd(g^2,F)\) divides \(g\), so (1) gives \(R\ge g\). This yields \(KR\ge h/2\).

There is also an exact restriction on the common factors of the two actual prefix sums. Put \(D=\gcd(U,Y)=\gcd(U,T(B))\). In the large range \(p>B+1\), as shown below, so the prime \(p\) is coprime to \(T(B)=B(B+1)/2\). Since \(D\mid Y\) and \(W=Y-p\), we have \(\gcd(D,W)=\gcd(D,p)=1\). Thus \(D\mid R\) with the full valuation of every prime dividing \(D\). Further, \(g^2\mid(J-h)^2=8Y+1\), so \(\gcd(D,g)=1\) and (1) gives
\[
D\frac{g^2}{\gcd(g^2,F)}\mid R,\qquad
g^2\le\frac{RF}{D}.
\tag{3}
\]
This multiplies the lower bound for \(K^2R\) by \(D\), and if \(F\) is squarefree then (3) yields \(KR\ge Dh/2\). For the square refinement, \(D^\sharp\mid R^\sharp\) and \(\gcd(D^\sharp,g)=1\). Thus \(\gcd(g^2,R^\sharp)\) divides \(R^\sharp/D^\sharp\). The bound \(Q\le F/17\) now gives \(g^2\le R^\sharp F/(17D^\sharp)\).

The Lean theorem `previous_cofactor_of_hit` derives both divisibilities in (1) from the two equalities using the project's definitions of the three prefix sums. [Lean certificate](MdcDoPrefixoAnterior.lean)

## Explicit constants

The existing continuous coverage gives \(B>B_0=36\cdot10^{12}\) for a second coincidence. Put \(z_x=T(x)/P(x)\). The explicit Axler bounds used in the primitive-cofactor argument give \(\log x-0.52<z_x<\log x\) for \(\log x\ge29\). Since \(z_B>4\), we have \(Y-U=(1-2/z_B)T(B)>T(B)/2>B+1\). As \(P(B+1)-U\le B+1\), this gives \(p>B+1\). Also
\[
h=\frac{2U}{J}>\frac{B}{2w},
\]
since \(2U=B(B+1)/z_B\), \(J\le2B\), and \(z_B<w\). [Coverage through \(36\cdot10^{12}\)](cobertura_36t.json), [Prime-sum bounds](PrimitiveCofactor.md), [Axler, Theorems 1.1 and 1.2](https://numdam.org/item/10.5802/jtnb.1081.pdf)

We have \(p\le Y<T(B)\le B^2\) and \(p^2<p(p+1)=2Yz_p<B(B+1)\log p\). First \(\log p<2w\), so \(p<2B\sqrt w\). The margin \(w/12-\log 2-(\log w)/2\) is increasing for \(w>31\) and positive at \(31\) by \(\log 2<0.7,\ \log31<3.5\). This gives \(\log p<w+\log 2+(\log w)/2<13w/12\), and thus
\[
p^2<\frac{13}{12}\frac{1001}{1000}B^2w
   <\left(\frac{25}{24}\right)^2B^2w,\qquad
p+1<\frac{21}{20}B\sqrt w .
\]
For the last step the difference of the coefficients is \(1/120\), and \(B\sqrt w>120\). Hence \(F< (42/5)B\sqrt w\), so \(h^2/(4F)>(5/672)B/w^{5/2}\). The functions \(B/(\log B)^{5/2}\) and \(B/\log B\) are increasing here. The following rational comparisons certify the numerical thresholds:
\[
31<\log B_0<125/4,\qquad
\sqrt{125/4}<28/5,\qquad
\frac{5 B_0}{672(125/4)^2(28/5)}>48\,000\,000.
\]
For reproducibility, all needed numerical comparisons follow by exact rational arithmetic:
    
    from fractions import Fraction as Q
    from math import factorial

    B0 = 36 * 10**12
    exp_lo = lambda x, n: sum(Q(x)**k / factorial(k) for k in range(n+1))
    exp_hi = lambda x, n: exp_lo(x, n) + Q(x)**(n+1) / factorial(n+1) / (1-Q(x)/(n+2))
    assert exp_hi(31, 80) < B0 < exp_lo(Q(125,4), 80)
    assert 2 < exp_lo(Q(7,10), 5) and 31 < exp_lo(Q(7,2), 10)
    assert Q(13,12)*Q(1001,1000) < Q(25,24)**2
    assert Q(125,4) < Q(28,5)**2
    assert Q(5,672)*B0 / (Q(125,4)**2 * Q(28,5)) > 48_000_000
    assert 28_565**2 < 17*48_000_000
    assert B0 / (4*Q(125,4)) == 288_000_000_000

At \(Y=28\) the exact values are \(B=9,\ t=7,\ p=11,\ U=W=17,\ g=1\). Hence \(R=1\) there. The large-range restrictions do not include this solution.

## What requires the precise upper equality

At a mere lower crossing \(Y=T(t)=C(B)\), let \(p\) be the first prime reaching \(Y\), and let \(n=P(p)-Y\), so \(0\le n<p\). In the gcd identity the argument is then \(8(p-n)+1\), and (1) uses that integer. The coarse size bound can still use \(8p+1\) as an upper bound. The squarefree refinement, the \(\ell\)-specific refinement, and the primitive factor \(17\) concern the actual top equality. In particular \(p-n\) need not be prime at a mere crossing.

The squarefree condition on \(8p+1\) itself holds with positive relative density among primes, without a condition on \(P(B)\). For each odd prime \(q\), the sole forbidden residue \(8p+1=0\bmod q^2\) is reduced. For finitely many \(q\), the prime number theorem in fixed progressions gives relative density \(\prod_q(1-1/\varphi(q^2))\). The contribution of a prime square with \(A<q\le X^{1/4}\) is \(O(X/(A\log X))\) by Brun–Titchmarsh and \(\sum_{q>A}1/\varphi(q^2)=O(1/A)\). For \(q>X^{1/4}\), count all integers in the residue class, giving \(O(X^{3/4}+\sqrt X)\). Letting \(A\to\infty\) yields the strictly positive infinite product. This does not assert any independence between that subfamily and the factorizations of \(P(B)\). [Brun–Titchmarsh as stated in Maynard, Theorem 1.1](https://ora.ox.ac.uk/objects/uuid%3Af34a2af4-c36d-4f9b-bad7-016a7a989203/files/m22685a8edf2e5142a452f7a8fd0f6ea3)
