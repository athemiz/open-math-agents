# Rational scaling of triangular nonprime prefixes

Write \(T(n)=n(n+1)/2\), \(P(x)=\sum_{p\le x}p\) and \(C(x)=T(x)-P(x)\). Suppose \(1\le x<y\) are nonprime cutoffs and \(C(x)=T(t_x)>0\) and \(C(y)=T(t_y)>0\). If

\[
 (2t_y+1,2y+1)=\frac{a}{b}(2t_x+1,2x+1),\qquad \gcd(a,b)=1,
\]

then \(x>36{,}200{,}000{,}000{,}000\), \(b\) is odd, and

\[
b+1>\frac{200}{103}(\log x)^2,\qquad
0<y-x<\frac{26x}{25(\log x)^2}.
\]

In particular, no denominator below 1867 occurs. This conclusion uses the recorded continuous lower-pair search. The integer-case proof needs a sieve only through 24,280. [Lower-pair coverage](ContinuousCoverage36200.md) · [Integer scalings of both sequences](NoIntegerScalingOfTriangularPrimePrefixes.md)

## Explicit comparison for large cutoffs

At a triangular lower prefix, the normalized prime sum is

\[
Q(x)=\frac{8P(x)}{(2x+1)^2}=1-\left(\frac{2t_x+1}{2x+1}\right)^2.
\]

The ratios are positive, so two centered pairs share a direction exactly when their \(Q\) values agree. Set \(L=\log x\) and \(f(L)=L^{-1}+(2L^2)^{-1}+(2L^3)^{-1}\). For \(x\ge 10^9\), Theorems 1.1 and 1.2 of Axler yield

\[
f(L)+\frac{3}{10L^4}<\frac{2P(x)}{x^2}<f(L)+\frac{53}{40L^4}.
\]

Here \(Q(x)=(x/(x+1/2))^2\,2P(x)/x^2\). Since \(1-(x/(x+1/2))^2<1/x\), applying the factor to the lower envelope loses less than \(2/(xL)<1/(1000L^4)\). The latter inequality follows from \(L>20\) and monotonicity of \(e^L/L^3\) above 20, with \(e^{20}>(5/2)^{20}>2000\cdot20^3\). Consequently

\[
f(L)+\frac{299}{1000L^4}<Q(x)<f(L)+\frac{53}{40L^4}<\frac1L+\frac{3}{5L^2}.
\]

The rational constants in the last comparison can be checked at \(L=20\). [Axler, Theorems 1.1 and 1.2](https://numdam.org/item/10.5802/jtnb.1081.pdf)

Let \(\alpha=103/100\) and \(D=\log(y/x)\). If \(D\ge\alpha/L^2\), then

\[
 f(L)-f(L+D)\ge \frac{D}{L(L+D)}
 \ge \frac{\alpha}{1+\alpha/20^3}L^{-4}
 > \left(\frac{53}{40}-\frac{299}{1000}\right)L^{-4}.
\]

This gives \(Q(y)<Q(x)\), so a common direction requires \(D<\alpha/L^2\). Also \(e^D-1\le D/(1-D)\), and \(\alpha/(1-\alpha/20^2)<26/25\), giving the gap bound. The quotient \(a/b=(2y+1)/(2x+1)<y/x\) has odd numerator and denominator, hence \(a-b\ge2\). The elementary inequality \(\log(1+u)\ge 2u/(2+u)\) for \(u\ge0\) then gives

\[
 \frac{2}{b+1}\le\log(1+2/b)\le\log(a/b)<D<\frac{103}{100L^2}.
\]

When \(L>31\), this implies \(b+1>192200/103>1866\), hence \(b\ge1867\) by oddness.

## Exhausting the recorded cuts

The 21 recorded pairs through \(36{,}200{,}000{,}000{,}000\) have distinct exact values of \(Q\). The pair \((x,t_x)=(1,1)\) has \(Q(1)=0\), while \(Q(y)>0\) for all \(y>1\). The other 20 have minimum

\[
 \frac{48648043219331185450654680}{1463011842296172610415847721}
 > \frac1{31}+\frac{3}{5\cdot31^2}=\frac{158}{4805}.
\]

Every cutoff above the recorded range has \(\log y>31\), verified by \(e^{31}<(68/25)^{31}<36\cdot10^{12}\). The analytic upper envelope there is below \(158/4805\). Thus none of the 21 directions can return at any height. The arithmetic of this argument and the continuity metadata are checked by `python verify_centered_lower_rays.py`. Passing `--primesum /path/to/primesum` also verifies both prime-sum modes on all 21 cutoffs. The script uses the existing lower-pair inventory for exhaustiveness. [Verifier](verify_centered_lower_rays.py) · [Pair inventory](cobertura_36t.json) · [Coverage extension](coverage_to_36200b.json)
