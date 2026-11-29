# Small reduced denominators at exponentially growing triangular indices

Write \(T(t)=t(t+1)/2\), \(P(x)=\sum_{p\le x}p\) and \(C(B)=T(B)-P(B)\). Fix \(0<\eta<1/4\). Let \(t_n\) be positive integers with \(2t_n+1=c\beta^n(1+O(e^{-\kappa n}))\), for fixed \(c,\kappa>0,\ \beta>1\). Take the first prime \(p_n\) with \(P(p_n)\ge T(t_n)\). Put
\[
 q_n=\frac{2t_n+1}{\gcd(2t_n+1,2p_n+1)} .
\]
For sufficiently large \(N\), the number of indices \(N\le n<2N\) with \(q_n\le\exp((\log N)^{1+\eta})\) is at most
\[
 \exp\!\left(O\big((\log N)^{3/4+\eta}(\log\log N)^{1/4}\big)\right)=N^{o(1)}.
\]
Constants may depend on the family and on \(\eta\). This applies to \(t_n=2^n-1\), which contains the triangular indices of every even perfect number, and separately to each fixed positive Pell family \(T(t_n)=D y_n^2\) ordered by powers of its fundamental positive unit. It includes indices at which the first prime prefix skips the target. Both exceptional indices and exact hits with large denominators remain possible. [Original problem](https://mathoverflow.net/questions/212985) · [Pell parametrizations and fixed-degree bound](RationalDirections.md)

At every triangular nonprime prefix \(C(B)=T(t)>0\) with \(B\ge4\) nonprime, let \(p\) be the first prime with \(P(p)\ge T(t)\), \(r=(2p+1)/(2t+1)\), and \(s=(2t+1)/(4(B-t))\). In \(Z\le r\le2Z\) the number of distinct pairs \((r,s)\) with both reduced denominators at most \(\exp((\log Z)^{1+\eta})\) satisfies the displayed bound with \(Z\) in place of \(N\). A repeated pair contributes once.

## The complex neighborhoods of the two graphs

The prime-sum estimates give \(s=f(r)+O(e^{-c_1Z})\) for the two-center problem. For the exponential family use \(s=n\) and \(f_*(r)=(U(r^2)-\log r-\log(c/2))/\log\beta\), with the same form of error. Indeed the first crossing gives \(\log p=U(r^2)+O(e^{-c_1Z})\). The identity \(2p+1=r(2t_n+1)\) gives the second formula with an additional exponentially small error in \(n\asymp r^2\). [Derivation and definitions of \(S,U,K,V,f\)](FullExpansion.md) · [Axler, equation (1.3)](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf#page=2)

Set \(\tau=\log(r/Z)\) and \(J=[0,\log 2]\). On a fixed complex neighborhood of \(J\) the centered smooth ordinate \(h_Z(\tau)=f(Ze^\tau)-aZ^2e^{2\tau}+c_Z\) is holomorphic and satisfies \(h_Z(\tau)=b\tau+O(Z^{-2})\). Here \(a=1,b=-1,c_Z=\log Z+3/4\). For the second model replace \(f\) by \(f_*\) and take \(a=1/\log\beta,\ b=-a,\ c_Z=a(\log Z+\log(c/2)-1/2)\).

For this complex estimate extend the logarithmic integral in \(S(v)\) as \(\operatorname{Ei}(2v)\) on a sector about the positive real axis of half-angle strictly less than \(\pi/2\). Uniformly there,
\[
 \operatorname{Ei}(2v)=\frac{e^{2v}}{2v}\left(1+(2v)^{-1}+O(|v|^{-2})\right).
\]
Integrate \(e^z/z\) twice by parts from radius one along the ray to \(2v\). Bound the remainder by splitting the ray at half its length and using \(\Re z\gg |z|\). The initial values on the unit arc are bounded. Thus \(S(v)=v-1/2+O(1/v)\). On a smaller sector Rouché's theorem on a unit circle about \(w+1/2\) gives a unique solution \(v=U(w)=w+1/2+O(1/w)\). The derivative estimate from Cauchy's formula gives \(S'=1+O(|v|^{-2})\) on a smaller sector, hence these inverses agree locally and are holomorphic. From their definitions \(K(v)=v+5/4+O(1/v)\) and the same argument gives \(V(w)=w-5/4+O(1/w)\). Substitute into \(f(r)=V(U(r^2)-\log r)\) and \(f_*\). A sufficiently thin fixed neighborhood of \(J\) keeps every inverse argument within the sectors.

## A determinant lower bound uniform in the degree

Use columns indexed by \(k,j\ge0,\ k+2j\le d\), ordered by \(k\) and then \(j\). Let \(m\) be their number, \(D=m(m-1)/2\). For distinct ordered nodes \(\tau_l\in J\), write \(V_\tau=\prod_{h<l}(\tau_l-\tau_h)\). For the model columns \(e^{k\tau}(b\tau)^j\), the absolute evaluation determinant divided by \(V_\tau\) is at least
\[
 |b|^{\sum j}\Big/\prod_{a'=0}^{m-1} a'!
 \ \ge\ \exp(-C m^2\log(m+1)).
\]
Indeed for ordered nonnegative lists \(\tau_l,v_s\), the exponential series and Cauchy–Binet give \(\det[\exp(\tau_l v_s)]\ge V_\tau V_v/\prod_{a'=0}^{m-1}a'!\). Apply the formula first to finite truncations of degree at least \(m-1\). Every summand is nonnegative. A generalized Vandermonde on strictly positive increasing nodes is nonzero because a polynomial with \(m\) monomials has at most \(m-1\) positive zeros counted with multiplicity, by division by its first monomial and Rolle's theorem. Its sign is positive by coalescing the nodes at 1, where the derivative determinant is the Vandermonde of the increasing exponents. Continuity allows zero nodes. The first set of powers \(0,\ldots,m-1\) gives the displayed term. Now cluster the \(v_s\) at each \(k\), with one node for each \(j\). Divide by the within-cluster Vandermondes and take the limit. The resulting columns are \(e^{k\tau}\tau^j/j!\), and the cross-cluster factors are powers of positive integers. Multiplication by the factorials and \(b^j\) proves the bound.

For the actual smooth columns \(e^{k\tau}h_Z(\tau)^j\), taking successive row divided differences gives the determinant divided by \(V_\tau\). The Cauchy integral formula for a divided difference of order \(l\) on a fixed enclosing contour bounds each entry by \(\exp(C(d+l+1))\), uniformly in all node spacings. Replacing \(h_Z\) by \(b\tau\) changes each entry by at most \(Z^{-2}\exp(C(d+l+1))\), by the complex estimate and the difference-of-powers identity. Expansion of the determinant thus bounds the change after division by \(V_\tau\) by \(Z^{-2}\exp(C(m^2+md+m\log(m+1)))\). Choose
\[
 d=\left\lfloor c_2(\log Z/\log\log Z)^{1/4}\right\rfloor
\]
with \(c_2>0\) sufficiently small and \(Z\) sufficiently large. Since \(m\asymp d^2\), the perturbation is at most half the model lower bound. In absolute value the smooth determinant lies between \(V_\tau\exp(-C m^2\log(m+1))\) and \(V_\tau\exp(Cm^2)\).

## Rational separation at the discrete cutoffs

Let \(H=\exp(K(\log Z)^{1+\eta})\), for fixed \(K>0\). There is at most one observed rational ordinate of denominator at most \(H\) over a given abscissa, since different such ordinates differ by at least \(H^{-2}\) and both lie within \(O(e^{-c_1Z})\) of the model. Different rational abscissas of denominator at most \(H\) give node gaps at least \(1/(2ZH^2)\). The centered discrete determinant at \(m\) observed pairs differs from the smooth determinant by at most \(\exp(-c_1Z+O(md+m\log(m+1)))\), using the value errors on \(J\) before divided differences. This is smaller than half the smooth lower bound since \(D\log(2ZH^2)+C m^2\log(m+1)=o(Z)\). Thus every such observed determinant is nonzero.

Rowwise denominator clearing in the columns \(r^k s^j\), followed by the triangular polynomial basis change \(s\mapsto s-ar^2+c_Z\), gives the lower bound \(\exp(-E)\) for this nonzero centered determinant, where
\[
 E=\Big(\sum k\Big)\log Z+(d+\lfloor d/2\rfloor)m\log H .
\]
The factor \(Z^{-\sum k}\) comes from \(e^{k\tau}=(r/Z)^k\). In any interval of \(\tau\)-length \(\delta\), the smooth determinant is at most \(\delta^D\exp(Cm^2)\). Set \(\delta=\exp(-(E+C'm^2)/D)\) with \(C'\) large enough. Both this bound and the discrete perturbation are less than \(\exp(-E)/2\). Therefore each interval contains fewer than \(m\) observations and their total is
\[
 O\!\left(m\exp\big(C(1+(\log Z+\log H)/d)\big)\right).
\]
This gives the announced exponent. For the exponential family \(r\asymp\sqrt N\) on \(N\le n<2N\), so a bounded number of octaves and a fixed \(K\) suffice. Each \(n\) labels its own pair. [Exact determinant checks](check_growing_degree.py)
