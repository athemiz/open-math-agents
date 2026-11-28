# Where a small outside squareclass can occur

At a triple coincidence put \(Y=T(t)=C(B)=P(p)\), where \(P\) is the sum of the primes through its argument. Write \(r=(2B+1)/(2t+1)=y/x\) in lowest terms and \(g=\gcd(2B+1,2t+1)\). Let \(d\) be the squarefree part of \((8(Y-P(B))+1)(8(Y+2P(B))+1)\). The two middle squares imply that \(r\) supplies a rational point on \(E_d:W^2=X(X+d)(X+4d)\), with \(X=-2dr^2\). Its ordinate can be taken positive. [The construction and proof that \(d>1\)](OuterTermsOfThePrimeSums.md)

Put \(L=\log Z\) and \(H=L^{3/5}(\log L)^{-1/5}\). There are absolute constants \(a,b,c>0\) such that in **every** sufficiently large interval \([Z,2Z]\) the following hold.

* All prime endpoints of coincidences with \(d\le \exp(aH)\) lie in at most \(\exp(bH)\) intervals. Each interval has length \(O(Z\exp(-4bH))\).
* Except for a set of starting positions of length \(O(Z\exp(-cH))\), the whole interval \([s,s+Z\exp(-2bH)]\cap[Z,2Z]\) contains no prime endpoint of a coincidence with \(d\le\exp(aH)\). This follows by extending each covering interval to the left.
* If \(g\le\exp(aH)\) as well, at most one coincidence occurs per direction \(r\). There are at most \(\exp(bH)\) such coincidences in the band.

These assertions already hold for crossings \(Y=T(t)=C(B)\) if \(p\) is taken to be the first prime with \(P(p)\ge Y\), regardless of whether the third equality holds. The outside squareclass is then computed from this \(Y\). The covering intervals may still contain an isolated solution. Large squarefree parts have to be treated separately.

## Locating a direction by the actual prime sums

Write \(w=\log B\) and \(H(w)=w^{3/5}(\log w)^{-1/5}\). Partial summation in the prime number theorem with the Vinogradov–Korobov error gives, for some absolute \(\kappa>0\),
\[
 P(v)=\operatorname{li}(v^2)+O(v^2\exp(-\kappa H(\log v))).
\]
Indeed \(P(v)=v\pi(v)-\int_2^v\pi(u)\,du\). For the main term the derivative is \(v/\log v\). Split the error integral at \(\sqrt v\) and decrease \(\kappa\) to absorb powers of \(\log v\). [Johnston–Yang, prime-counting estimates](https://arxiv.org/abs/2204.01980)

The identity \((2t+1)^2=(2B+1)^2-8P(B)\) now gives
\[
 1-r^{-2}=F(w)+O(\exp(-\kappa_1 H(w))),\qquad
 F(w)=2e^{-2w}\operatorname{li}(e^{2w}).
\]
Expanding the integral to two terms gives \(F(w)=1/w+1/(2w^2)+O(w^{-3})\). Its derivative follows from the exact formula \(F'=2/w-2F=-1/w^2+O(w^{-3})\).

At a coincidence \(P(p)=T(B)-P(B)\), so \(p\sim B\sqrt{\log B}\). In the band \(Z\le p\le2Z\) we have \(B\asymp Z/\sqrt L\) and \(w=L-\tfrac12\log L+O(1)\). For a single \(r\) the mean value theorem confines every such \(w\) to an interval of diameter \(O(\exp(-c_0H))\), absorbing \(L^2\) by decreasing the constant. This also confines \(p\). Indeed \(\operatorname{li}(p^2)=e^{2w}/2-\operatorname{li}(e^{2w})+O(Z^2\exp(-c_1H))\), the derivative of the smooth function on the right is \(e^{2w}(1-1/w)\), and the derivative of \(\operatorname{li}(p^2)\) is \(p/\log p\). Thus for each \(r\) all prime endpoints in the band fit in an interval of length \(O(Z\exp(-c_2H))\). These constants are absolute and independent of the elliptic curve.

## Uniformly counting directions as the squareclass grows

Over \(\mathbf Q(\sqrt d)\) send \((X,W)\) to \((X/d,W/(d\sqrt d))\) on the fixed curve \(E_1\). The abscissa is \(-2r^2\), a rational number of logarithmic height at most \(2\log(2B+1)+O(1)\). On the fixed curve twice the canonical height differs from the abscissa height by a bounded constant. The canonical height is preserved under the isomorphism. In particular the rational points being counted on each \(E_d\) have canonical height \(O(L)\) with an absolute implied constant. Northcott finiteness on \(E_1\) in degree at most two gives an absolute \(\mu>0\) bounding below the canonical heights of **all** nontorsion points from all these twists. Consequently distinct classes modulo torsion on a single twist are separated by at least \(\sqrt\mu\) in the height norm. Packing balls of radius \(\sqrt\mu/2\) yields at most \(4(1+C\sqrt L)^{R_d}\) points on each eligible twist \(d>1\), where \(R_d\) is its algebraic rank. The torsion order four is proved in the linked construction above. [Silverman, *The Arithmetic of Elliptic Curves*, Chapters VIII and X](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf)

For completeness, complete 2-descent embeds \(E_d(\mathbf Q)/2E_d(\mathbf Q)\) in two rational squareclasses represented away from the roots by \(X\) and \(X+d\). Let \(\ell\nmid6d\). If \(v_\ell(X)<0\), all three factors in the cubic have that valuation, which must be even. Otherwise at most one factor can vanish modulo \(\ell\), and its valuation is even. At a point of order two the descent values are products of root differences, also units away from \(6d\) up to squares. Each coordinate therefore has at most \(2^{1+\omega(6d)}\) choices, including the sign. Full rational 2-torsion gives \(2^{R_d+2}\le 2^{2+2\omega(6d)}\). This is an unconditional upper bound for the algebraic rank. [Silverman, Chapter X, Proposition 1.4](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf)

Set \(D=\exp(aH)\). If \(d\le D\), then \(\omega(6d)\ll\log(6D)/\log\log(6D)\): a number with \(k\) distinct prime factors is at least \(k!\). Since \(\log H\sim(3/5)\log L\), summing the point counts over \(d\le D\) gives at most \(\exp(C_0 aH)\) directions for an absolute \(C_0\) and sufficiently large \(Z\) (the threshold may depend on \(a\)). Choose \(b>0\) with \(4b<c_2\), then \(a>0\) small enough that \(C_0a<b\) and \(a<c_0\). The first two assertions follow.

For the last assertion, a primitive direction fixes \(y\), and \(2B+1=gy\). Distinct possible \(B\)'s for that direction differ by at least \(y/2\). If one has \(g\le\exp(aH)\), then \(y/2\gg (Z/\sqrt L)\exp(-aH)\). This exceeds the entire permissible width \(O((Z/\sqrt L)\exp(-c_0H))\) for \(B\). Finally \(P(p)\) is strictly increasing on primes, so \(B\) fixes at most one \(p\).

For the version with \(Y=T(t)=C(B)\) and its first upper prime, the extra error \(0\le P(p)-Y<p\) is absorbed by the prime-sum error above. The two middle square roots and the point of the twist are unchanged. The first upper prime is unique by definition.

## Counting nearly one direction per squareclass on the exponential scale

There is a sharper uniform estimate. For every fixed \(a>0\), \(D=\exp(aH)\), the total number of directions counted above is at most \(D\exp(o(H))\) as \(Z\to\infty\).

Indeed take any nontorsion point on \(E_d(\mathbf Q)\); let \(m/n\), in lowest terms with \(n>0\), be its abscissa on \(E_1\). Its ordinate is a rational multiple of \(\sqrt d\). Thus the nonzero integer \(mn(m+n)(m+4n)\) is \(d\) times a rational square and is divisible by \(d\). Its absolute value is at most \(10\max(|m|,n)^4\). The fixed-curve height comparison gives \(\widehat h\ge(\log d)/8-O(1)\). Combining this with the absolute positive minimum already proved yields \(\widehat h\ge c_3(1+\log d)\) for every nontorsion point on every twist. The same packing proof and rank bound now give
\[
 \#\{\text{directions on }E_d\}
 \ \ll\left(C\bigl(1+L/(1+\log d)\bigr)\right)^{\omega(d)+2}
\]
with absolute constants.

For \(d\le\exp(\sqrt L)\) the earlier factorial rank bound gives at most \(\exp(O(\sqrt L))\) directions altogether. For larger \(d\) put \(A=C'(1+\sqrt L)\ge1\). The sum of the improved bounds over these \(d\le D\) is at most a constant times
\[
 A^2\sum_{d\le D} A^{\omega(d)}
 \ \le\ A^2D\prod_{\ell\le D,\ \ell\ {\rm prime}}\left(1+\frac{A-1}{\ell}\right).
\]
The inequality follows by expanding \(A^{\omega(d)}\) over squarefree divisors and summing multiples. Partial summation of the prime counting bound gives \(\sum_{\ell\le D}1/\ell=O(\log\log D)\), so the product is at most \(\exp(O(\sqrt L\log L))=\exp(o(H))\). This proves the estimate. In particular, if the absolute single-direction width is \(O(Z\exp(-c_2H))\), any fixed \(0<a<c_2\) gives covering intervals of total length at most \(Z\exp(-(c_2-a-o(1))H)\).

For example, all lower crossings of class \(d\le\exp(0.10H)\) have their first upper prime in intervals of total length \(O(Z\exp(-0.10H))\) in every sufficiently large \([Z,2Z]\). To retain an explicit coefficient, use Bellotti's prime-counting error with coefficient \(0.212579\). In partial summation split the integral at \(v^\alpha\) for a fixed \(\alpha<1\) sufficiently close to 1; the initial part is \(O(v^{2\alpha})\) and \(H(\alpha w)\sim\alpha^{3/5}H(w)\). Also \(H(L-\tfrac12\log L+O(1))=H(L)+o(1)\). The powers of \(L\) from the derivative estimates are \(\exp(o(H))\). Thus \(c_2=0.21\) is valid in the single-direction width. Summing \(\exp((0.10+o(1))H)\) intervals leaves the stated bound. No specific numerical starting value of \(Z\) is asserted. [Bellotti, page 3 following Theorem 1.3](https://arxiv.org/pdf/2306.10680#page=3)

For a fixed \(d\) the direction count in the first assertion can be replaced by \(O_d(L^{R_d/2})\). A separate height-packing argument bounds the number of occupied dyadic bands over a much longer range of heights for rank-two classes. [Packing directions at fixed squareclass](QuadraticFieldsAtFourTerms.md)
