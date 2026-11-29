# The cofactor outside two primes of arbitrary size

At a positive triple use the primitive integers \(h,J,D,E\) and \(Q=hJDE/4\) from the three-prime theorem. They satisfy \(h+E=J+D\). Put \(R=J/h\). For two distinct primes \(a,b\), define \(K=Q/(a^{v_a(Q)}b^{v_b(Q)})\). Both primes may vary from one hypothetical triple to another. For sufficiently large \(B\) there is an absolute, effective constant \(c>0\) such that
\[
             \log(4K)\ \ge\
           c\left(\frac{\log R}{1+\log\log R}\right)^{1/3}.
\]
In particular the part of \(Q\) left after removing its **two largest prime-power factors** tends to infinity along any hypothetical sequence of triples with \(B\to\infty\). If the three centered indices have gcd one, there is the stronger lower bound \(K\gg(\log B)^{1/4}/\sqrt{\log\log B}\). The results concern the factorization of genuine coincidences; they allow products with large cofactors. [Primitive factors and known triple](ThreePrimeFactors.md) · [Factor estimates used below](TresPrimosNoProduto.md)

It suffices to prove the claims when \(a,b\) are the primes whose full prime powers in \(Q\) are largest. Every other choice has at least as large a cofactor. In particular both divide \(Q\), which has at least three distinct prime divisors. Order the chosen primes by base, \(a<b\), whenever the larger base is needed. Write \(C=4K\ge4\). After stripping both selected primes from each of \(h,J,D,E\), the four remaining coefficients have product \((4Q)_{\{a,b\}'}\le C\).

## A bound unless the primitive lower gap is small

For \(R\ge2^{16}\), at least one of the following holds:
\[
                  h\le64C^5,\qquad \sqrt R\le1000C^2\log R.                 \tag{1}
\]
Suppose both fail. All four factors exceed \(C\), so each contains \(a\) or \(b\). Neither prime divides three of the factors: the linear relation would then force it into the fourth, contrary to primitivity. Each prime therefore occurs twice, and each factor contains just one of the two bases. The inequalities \(D/J>\sqrt R/5\) and \(E/D-1<5/\sqrt R<1/C\) rule out the same base in both upper factors. Indeed a ratio of two such factors is \((c_1/c_2)q^e\) with \(c_i\le C\). If it exceeds one then its denominator in lowest terms is at most \(C\), also for \(e<0\) since \(c_2q^{-e}<c_1\). Its excess is at least \(1/C\). Thus each selected prime occurs on both sides.

Relabel the two primes for this paragraph so that
\[
 h=\alpha a^i,\quad J=\beta b^j,\quad W=\lambda a^l,\quad L=\gamma b^k,
 \qquad \{L,W\}=\{D,E\}.
\]
The coefficient product \(\alpha\beta\gamma\lambda\le C\). Let \(n=k-j,\ m=l-i\), and let \(\varepsilon=1\) for \(L=E\), \(-1\) for \(L=D\). Both exponents are positive since \(D/J>\sqrt R/5>C\). From \(L-\varepsilon J=W-\varepsilon h\) and coprimality of \(a^i,b^j\) one gets the positive integer
\[
 u=(\gamma b^n-\varepsilon\beta)/a^i
   =(\lambda a^m-\varepsilon\alpha)/b^j .
\]
Put \(s=j-2n\). Since \(J^3/L^2=(\beta^3/\gamma^2)b^s>8h\), we have \(s>0\) and \(b^s>8h/C^3\).

The quantity
\[
 M=(L/J-\varepsilon)\left(\frac{J^3}{hL^2}-16\right)
   =\frac{u(\beta^3 b^s-16h\gamma^2)}{\alpha\beta\gamma^2}
\]
satisfies \(|M+16\varepsilon|<1000\log R/\sqrt R\). This follows from the explicit bound after identity (1) in the preceding factor estimate; on \(R\ge2^{16}\) each of its terms is bounded by a constant times \(\log R/\sqrt R\), with total constant below 1000. The assumed inequalities and \(\alpha\beta\gamma^2\le C^2\) imply \(M=-16\varepsilon\) by integrality. Consequently
\[
 u\beta^3b^s=16\alpha\gamma^3 b^n-32\varepsilon\alpha\beta\gamma^2 .
\]
Thus \(b^{\min(n,s)}\le32C^2\). But \(b^s>8h/C^3\) and \(b^n=(uh+\varepsilon\alpha\beta)/(\alpha\gamma)\ge(h-C)/C\). Both exceed \(32C^2\) when \(h>64C^5\). This proves (1). [Archimedean estimate for \(M\)](TresPrimosNoProduto.md) · [Lean verification of the integer identity and its divisibility consequence](MovingCofactor.lean)

When the centered gcd is one, \(h=B-t>B/(2\log B)\). The share bounds give \(4\log B-7<R<4\log B+1\). The first alternative in (1) yields \(K\gg(B/\log B)^{1/5}\); the second gives \(K\gg R^{1/4}/\sqrt{\log R}\). This proves the claimed stronger bound for this family. [Lower gap and reciprocal estimates](../grades-dos-tres-indices/README.md) · [Primitive ratio](../escala-do-complemento/README.md)

## Bounding the two freely chosen bases

It is enough to consider \(R\ge C^{100}\); otherwise \(\log C>(\log R)/100\). In this range \(\sqrt R>1000C^2\log R\), by monotonicity of \(\sqrt R/\log R\) and the inequality at \(C^{100}\) for \(C\ge4\). By (1), \(h\le64C^5\le C^{10}\). Put \(H=C^{10}\) and \(C_1=\max(C^3,16HC^2)\le C^{14}\).

We claim \(b\le C_1^{18}\). Otherwise \(b>h\) and \(b\) is odd. Define \(V=E/D\), \(F=16hDE/J^3\), \(v=v_b(V)\), and \(f=v_b(F)\). From \(D,E<J^{3/2}\) one has \(|v|\le1.5\log J/\log b\), \(|f|\le3\log J/\log b\). Write \(V=v_0a^i b^v,\ F=f_0a^j b^f\), with signed integer exponents. The numerators and denominators of \(v_0,f_0\) are at most \(C_1\): strip the two primes from \(D,E,J\) and include \(16h\) in the residual factor for \(F\). Now
\[
                         Z=V^f/F^v=a^{if-jv}v_0^f/f_0^v .
\]
The numerator and denominator of the last rational factor are at most \(C_1^{|f|+|v|}<J^{1/4}\) if at least one exponent is nonzero, with the same weak bound if both vanish. Invert \(Z\) when necessary to make the exponent of \(a\) nonnegative. The denominator is then at most \(J^{1/4}\). If \(Z\ne1\), this gives \(|\log Z|\ge\log(1+J^{-1/4})\ge\tfrac12J^{-1/4}\).

On the other hand \(0<\log V<5/\sqrt R,\ 0<\log F<3\log R/R\). Thus \(|\log Z|<20\sqrt H\log J/\sqrt J\) when at least one exponent is nonzero. This is less than \(\tfrac12J^{-1/4}\): use \(J\ge C^{100}\), \(\log J\le J^{1/8}\) and \(40C^5<J^{1/8}\). Hence \(Z=1\). If \(f\ne0\), this would imply
\[
 3/\sqrt R <\log V \le |v|\log F
                 < 4.5(\log J)^2/R,
\]
which fails since \((\log J)^2\le J^{1/4}\) and \(\sqrt R\ge\sqrt J/C^5\). The strict lower bound for \(\log V\) follows from \(\log V\ge(J-h)/E\) and \(E/J<\sqrt R/4+1\). Thus \(f=0\), and \(Z=1,\ F>1\) force \(v=0\). Writing \(d,e,j_b\) for the \(b\)-valuations of \(D,E,J\), this gives \(d=e,\ 2d=3j_b\). Either all three vanish or all three are positive. The first case contradicts \(b\mid Q,\ b>h\). The second forces \(b\mid h\). This proves \(b\le C^{252}\). [Strict positivity of \(\log F\)](TwoOddPrimes.md)

## An effective lower bound for the cofactor

Use only \(V=v_0 a^i b^v\), where numerator and denominator of \(v_0\) are at most \(C\). At this stage \(b\le C^{252}\) and \(\log J\le1.1\log R\). The three rational bases have logarithmic heights at most \(\log C,252\log C,252\log C\), respectively. The exponent of \(v_0\) is one and the other exponents have absolute value below \(3\log R\). Discard any trivial bases or exponents. Matveev's real-field inequality applies since \(V-1>0\). With \(A=2\cdot30^6\cdot3^5\cdot252^2\) it yields
\[
 \tfrac12\log R-\log5
      < A(\log C)^3(1+\log(3\log R)),
\]
where \(V-1=(J-h)/D<5/\sqrt R\) gives the left side. This inequality and the alternative \(R<C^{100}\) prove the assertion. The allowed \(S\)-unit bases vary with the triple, and the resulting constant is independent of both primes. [Matveev's theorem](https://www.mathnet.ru/eng/im314) · [Multiplicative formulation](https://doi.org/10.1016/j.jnt.2020.05.005)
