# Every triple requires two distinct odd primes

At every positive triple, the primitive product \(Q=P(B)C(p)/G^4\) has **at least two distinct odd prime divisors**. Here \(G=\gcd(2t+1,2B+1,2p+1)\). At 28 the product is \(646=2\cdot17\cdot19\). This condition allows arbitrary prime sizes, exponents and common scales.

Divide \(B-t,B+t+1,p-t,p+t+1\) by \(G\), calling the factors \(h,J,D,E\). Then \(h+E=J+D\), \(Q=hJDE/4\), and \(R=J/h\). The previous support theorem rules out at most one odd prime in \(Q\) whenever \(h>1\). We give a separate argument for \(h=1\). The earlier frontier removes every triple through the stated lower anchor except 28, so at a second triple \(R>116,\ 2J<D<E<3D/2\) and \(E<J\sqrt R\). [Support theorem for \(h>1\)](TresPrimosNoProduto.md) · [Continuous frontier](../cruzamentos-triangulares-primos/README.md)

Put \(F=16hDE/J^3\). In fact \(1<F\le1+3\log R/R\) at every second triple. For the strict lower bound put \(z=Y/P(B)\) and \(\Delta=C(p)/Y-z\). We have \(z=((J-h)^2-G^{-2})/(4hJ)\ge(R-2)/4\). The reciprocal prime-sum estimates give \(\Delta>\log(p/B)-0.02>1.5\). Indeed \((p+1/2)/(t+1/2)>\sqrt{32}\) and \((B+1/2)/(t+1/2)<59/58\) give \(p/B>5\). Thus \(F=16z(z+\Delta)/R^2>(R-2)(R+4)/R^2>1\). The upper bound is the established estimate on the two underlying prime sums. [Prime-sum ratio estimates](../../PrimePowerShare.md)

## Two ratios using the same two primes

Suppose \(h=1\) and all prime factors of \(Q\) belong to \(\{2,q\}\), with \(q\) an odd prime. Allow a missing prime by using exponent zero. Then \(J=R\) is even, \(E-D=J-1\), and
\[
            F=2^u q^b,\qquad V=E/D=2^v q^a
\]
for integers \(u,v,a,b\). Since \(D,E<J^{3/2}\), the two exponents satisfy
\[
                 |a|\le\frac{3\log J}{2\log3},\qquad
                 |b|\le\frac{3\log J}{\log3}.
\]
For \(J\ge2^{16}\) the endpoint estimates give \(D/J>\sqrt J/5\) and \(E/J<\sqrt J/4+1\). Consequently
\[
 \frac{3}{\sqrt J}<\frac{J-1}{E}\le\log V
            \le\frac{J-1}{D}<\frac5{\sqrt J},\qquad
          0<\log F<\frac{3\log J}{J}.
\]
The integer multiple \(a\log F-b\log V=(au-bv)\log2\) has absolute value at most
\[
         \frac{9(\log J)^2}{2J}+\frac{15\log J}{\sqrt J}<\log2 .
\]
Both terms decrease above \(2^{16}\). At that endpoint use \(\log J<11.2\), \(\sqrt J=256\), and \(\log2>0.69\). Hence \(a\log F=b\log V\). If \(b\ne0\), then
\[
                    3\sqrt J<\tfrac92(\log J)^2 ,
\]
which fails at \(2^{16}\) and beyond, since \((\log J)^2/\sqrt J\) decreases there. If \(b=0\), positivity of \(\log F\) forces \(a=0\); then \(V\) is a power of two strictly between 1 and \(3/2\), also impossible. This excludes all \(J\ge65{,}536\) without a bound on \(q\).

## All smaller lower factors

For each even \(116<J<65{,}536\) whose odd part is 1 or a prime power, let \(W,L\) be the even and odd upper factors. If \(q\mid J\), enumerate the powers \(L=q^\gamma\) with \(2J<L<J\sqrt J\); the relation then gives \(W=L\pm(J-1)\). When \(J\) is a power of two, enumerate a power-of-two \(W\) directly. If \(W\) has an odd divisor, it must be the unique prime dividing \(L>1\), and hence divides \(J-1\). This gives the complete list of bases for the remaining loop.

The integer verifier checks 7,915 lower factors. Sixteen enumerated candidates pass the support, size and ratio filters. The strict lower and rational upper bounds on \(F\) reject all sixteen, using \(\log J<0.7\,\mathrm{bitlength}(J)\). This proves the assertion in the remaining range. Run the verifier with Python 3. [Exact finite check](one_odd.py)
