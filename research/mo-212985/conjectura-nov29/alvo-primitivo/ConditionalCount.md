# Counting exact coincidences under a (7/8) zero-free half-plane

Assume \(\zeta(s)\ne0\) for \(\Re s>7/8\), with the usual interpretation away from the pole. Write \(P(x)\) for the sum of the primes through \(x\), \(T(t)=t(t+1)/2\), and \(C(B)=T(B)-P(B)\). The number of genuine coincidences \(P(p)=T(t)=C(B)\) with \(X\le p<2X\) is

\[
                    O\bigl(X^{149/228}(\log X)^C\bigr)
\]

for an absolute \(C\). The only additional input over the unconditional stationary-normal argument is the stated zero-free hypothesis. The proof below retains that input explicitly. The exact-coincidence count under the full Riemann hypothesis has a smaller exponent. [Stationary-normal argument](../somas-reais/StationaryNormals.md) · [Count under RH](../estimativa-da-cauda/ExactCount51Over86.md) · [Original question](https://mathoverflow.net/questions/212985)

## Smooth error and block sizes

Fiori and Jaskari's estimate under the stated hypothesis gives \(\psi(x)-x=O(x^{7/8})\), since \(x^{3/4}\log^2x=O(x^{7/8})\). Proper prime powers contribute \(O(\sqrt x\log^2 x)\), so the same bound holds for \(\theta(x)-x\). Partial summation with the weight \(u/\log u\) gives

\[
P(x)=I(x)+O\left(x^{15/8}/\log x\right),\qquad I(x)=\int_2^x u/\log u\,du.
\]

Indeed the endpoint contributes \(O(x^{15/8}/\log x)\). On the integral below \(\sqrt x\) the error is \(O(x^{15/16})\) by bounding the derivative of the weight, and on the rest that derivative is \(O(1/\log x)\). The same estimate applies both at the upper prime and at the lower cut \(B\asymp X/\sqrt{\log X}\). At a hit, the variations of \(p/\sqrt{2P(p)+1/4}\) and \(p/B\) from their smooth counterparts are therefore \(O(X^{-1/8}L^C)\), where \(L=\log X\). For the second rate use \(T(B)-P(B)=P(p)\) and the derivative \((T-I)'(b)\asymp X/\sqrt L\) on the lower scale. [Fiori and Jaskari, Theorem 1.4, proved in §5.2 using Theorem 5.3](https://arxiv.org/html/2609.23222v2#S5.SS2)

Set \(b=1/76\), \(W=X^{1/3+b}\), and \(H_0=X^{1/3-b/2}\). As before, sort starts of consecutive genuine coincidences into dyadic gap groups \(H\le p'-p<2H\), with both primes in the band. A last coincidence costs at most one. When \(H>W\), spacing gives \(O(X/W+1)\). For \(H_0\le H\le W\), divide the band into blocks of width \(W\). The first-order rank differences and area bounds apply, since \(W^5L^3/X^2=o(1)\). Set \(R=cW^3L^2/X\) with sufficiently large absolute \(c\). Blocks with noncollinear starts have primitive integral normals of size at most \(R\), and a normal of size \(r\) gives \(O(1+R/r)\) starts per block. The first-order secant error \(WL^{3/2}/X\) is smaller than the smooth tolerance \(\epsilon=X^{-1/8}L^C\). The collinear argument uses the unconditional irregular mesh of width \(X^{0.32}\). Its proof only needs that this mesh be \(o(H/L^a)\) for every fixed \(a\), which follows from \(0.32<1/3-b/2\). It costs \(O(X/W+X^{0.58401+\nu}(1+W/H))\) starts, for a fixed arbitrarily small \(\nu>0\). [Short-interval mesh and secant estimates](../../ThreeWayCurvatureBound.md)

## Shorter gaps

For \(X^{0.32}\le H<H_0\), the unconditional bound from the \(0.32\) mesh is \(O(H^2L^C+X^{0.58401+\nu})\). It gives the target exponent because \(H_0^2=X^{149/228}\). For \(H<X^{0.32}\), the earlier six-row table needs finer mesh choices. The exact verifier covers \(0\le u=\log H/\log X\le0.32\) with 24 intervals. Each interval is assigned a fixed mesh exponent \(\theta\) with \(u\le\theta\). On a given row, the previously established short-gap terms have exponents

\[
\theta+u,\qquad 2u,\qquad \mu(\theta)-u+\nu
\]

where \(\mu\) is the unconditional short-interval exception exponent. The first row uses \(\theta=17/30+10^{-5}\), so its mesh is pointwise regular and has only the first two terms. The verifier checks all the other rows against formula (4) of the earlier paper, by exact rational arithmetic. With \(\nu=10^{-5}\), every row is strictly below \(149/228\) before the fixed logarithmic factors. The 24 rows form a finite list, so the constants for their meshes can be fixed independently of \(X,H\). [Short-gap formula (4) and its derivation](../../ThreeWayCurvatureBound.md) · [Original density evaluator](../../check_density.py) · [Mesh verifier](check-count.py)

## Sum over noncollinear blocks

The stationary-normal length bound on each dyadic shell \(r\le R\) is \(O(L^C(\epsilon r^3+\sqrt\epsilon\,r^{4/3}))\). This is the earlier stationary-normal argument with the new tolerance. Its use of the Taylor bound away from stationary values requires \(R^{5/3}\epsilon=o(1)\), true because \(5b<1/8\). The smooth curve and its derivatives are unchanged. Summing the block weights over dyadic shells therefore gives

\[
O\left(L^C\left[\frac XW(\epsilon R^3+\sqrt\epsilon\,R^{4/3})+R^3\right]\right).
\]

The two factors multiplying \(X/W\), before fixed powers of \(L\), have exponents \(-1/8+9b<0\) and \(-1/16+4b<0\). The rounding term \(R^3\) has exponent \(9b<149/228\). The marked collinear term has exponent at most \(0.58401+\nu+3b/2<149/228\). Finally \(X/W=X^{149/228}\). Summing the \(O(L)\) gap groups proves the bound. An isolated further exact coincidence is compatible with this estimate.

Run `python -B check-count.py path/to/check_density.py` to verify the exponents independently of floating-point arithmetic. The analytic proof uses the earlier short-interval and stationary-normal estimates, with the zero-free hypothesis entering only in the smooth approximation.
