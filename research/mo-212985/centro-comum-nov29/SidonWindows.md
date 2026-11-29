# Four logarithmic indices of triangular nonprime prefixes

Let \(T(t)=t(t+1)/2=C(B)\) be the sum of positive nonprimes through a nonprime \(B\ge4\), and take the first prime \(p\) with \(P(p)\ge T(t)\), where \(P(p)\) is the sum of primes through \(p\). Define the rational directions \(r=(2p+1)/(2t+1)\) and \(s=(2t+1)/(4(B-t))\). Fix an integer \(H\ge1\) and count only pairs whose two reduced denominators are at most \(H\).

The number of distinct such pairs with \(r\le R\) is \(o_H(\log R)\) as \(R\) tends to infinity. Equivalently as a cutoff bound, the number of distinct pairs arising with \(p\le X\) is \(o_H(\log\log X)\). These estimates concern first crossings at actual lower hits and include every triple intersection with the denominator bounds. A single pair can arise at multiple cutoffs. [Earlier count with growing denominator bounds](GrowingDegree.md)

There is a local statement. Write \(Q=\operatorname{lcm}(1,\ldots,H)\) and let
\[
 k=Q^2(r^2-s).
\]
This is an integer. Fix any positive integer \(W\). In every sufficiently distant interval of \(W\) consecutive integer indices, all the positive differences between occupied indices are distinct. In particular, the number of occupied indices in that interval is at most \((1+\sqrt{1+8(W-1)})/2\). This is the Sidon property for a finite interval. The lower endpoint from which it holds can depend on \(H,W\).

## The integer determinant

The expansion at the two actual cutoffs gives, with \(A=7/16\),
\[
 r^2-s=\log r+\tfrac34-A/r^2+O((1+\log r)/r^4).
\]
Consequently \(x_k=\exp(k/Q^2-3/4)\) satisfies \(x_k=r-A/r+O((1+\log r)/r^3)\), and inversion gives
\[
 z_k=Qr=Q\big(x_k+A/x_k+O((1+\log x_k)/x_k^3)\big).
\]
In particular \(z_k\) is an integer within \(O_H(1/x_k)\) of \(Qx_k\). For large occupied \(k\) it is unique. It determines \(r\), and then \(s=r^2-k/Q^2\). [Expansion and coefficient calculation](FullExpansion.md)

Suppose \(k,k+i,k+j,k+i+j\) were occupied for arbitrarily large \(k\), with fixed positive integers \(i,j\); \(i=j\) is allowed. Put \(\alpha=e^{1/Q^2}\), \(u=\alpha^i\), \(v=\alpha^j\), and \(x=x_k\). The four leading arguments are \(x,ux,vx,uvx\). The integer
\[
 z_k z_{k+i+j}-z_{k+i}z_{k+j}
\]
would converge to \(Q^2 A(u-u^{-1})(v-v^{-1})\). Indeed the \(x^2\) terms cancel, the displayed constant comes from the cross terms, and the error is \(O_{H,i,j}((1+\log x)/x^2)\). The same calculation applies to a three-term progression by setting \(i=j\).

This limit is transcendental. The transcendence of \(e\) implies the transcendence of \(\alpha\) since \(\alpha^{Q^2}=e\). The displayed expression is the value of a nonconstant Laurent polynomial over the rationals at \(\alpha\), whose leading term has exponent \(i+j\) and nonzero coefficient. An algebraic value would make \(\alpha\) algebraic by clearing powers and applying the definition of algebraicity. An integer sequence cannot approach this limit. Therefore each fixed pattern is eventually absent. [Lean proof of the exact model identity and transcendence implication](SidonModel.lean) · [Build and check the axioms](build-sidon.ps1)

## From fixed patterns to a count

Two distinct pairs with the same positive difference \(i\) have initial indices \(k,k+j\) with \(j>0\). They supply exactly the forbidden pattern. For each fixed \(W\) there are finitely many positive \(i,j<W\). Beyond a common threshold, an interval containing \(a\) occupied indices must therefore satisfy \(\binom a2\le W-1\). Partitioning arbitrarily long intervals into blocks of length \(W\) gives upper asymptotic density \(O(W^{-1/2})\), uniformly in their starting positions after discarding the finite initial range. Taking \(W\) arbitrarily large gives zero upper Banach density. The largest index for \(r\le R\) is at most \(Q^2(\log R+O(1))\) for large \(r\). The bounded initial range contributes finitely many pairs, since \(r^2\sim\log p\) as \(p\) grows. This proves the first count. The same asymptotic gives \(r\ll\sqrt{\log X}\) for \(p\le X\), proving the second. [Exact check of the cancellation and the window bound](check_sidon_windows.py)
